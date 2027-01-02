import HananiTutteGenusThree.RibbonRealization
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Generic cycle coordinates and compass rotations

Two small generic tools for the explicit upper-bound rotation systems.

* `cycleCoordinatesOfSameCycle`: if a labelling is invariant under a permutation and all
  points with a given label lie in the permutation cycle of a non-fixed point `b`, then that
  label class carries explicit cyclic coordinates. This avoids writing explicit positions.
* `nextDir`, `prevDir`: the cyclic successor and predecessor among the present directions of
  a vertex with at most four compass directions, with their basic identities.
-/

namespace HananiTutteGenusThree.Upper

open Equiv Equiv.Perm HananiTutteGenusThree.Ribbon

set_option linter.unusedSectionVars false

section Cycles

variable {D U : Type} [Fintype D] [DecidableEq D]

theorem label_pow_eq (p : Perm D) (u : D → U) (hinv : ∀ d, u (p d) = u d) (b : D) (i : Nat) :
    u ((p ^ i) b) = u b := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply, hinv, ih]

/-- Cyclic coordinates of the cycle through a non-fixed point `b` of a permutation `p`, for a
label class contained in that cycle. -/
noncomputable def cycleCoordinatesOfSameCycle (p : Perm D) (u : D → U) (x : U) (b : D)
    (hb : u b = x) (hmove : p b ≠ b) (hinv : ∀ d, u (p d) = u d)
    (hfib : ∀ d, u d = x → p.SameCycle b d) : CycleCoordinates p u x :=
  have hL : 2 ≤ (p.toList b).length :=
    two_le_length_toList_iff_mem_support.2 (mem_support.2 hmove)
  { n := (p.toList b).length - 2
    pos := fun i => (p.toList b)[i.val]'(by have := i.isLt; omega)
    inj := by
      intro i j h
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff (nodup_toList p b)).1 h
    cover := by
      intro d
      constructor
      · intro hd
        have hm : d ∈ p.toList b := mem_toList_iff.2 ⟨hfib d hd, mem_support.2 hmove⟩
        obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hm
        exact ⟨⟨i, by omega⟩, hid⟩
      · rintro ⟨i, rfl⟩
        simp only [getElem_toList]
        rw [label_pow_eq p u hinv b i.val, hb]
    succ := by
      intro i
      have h1 : ((i + 1 : Fin ((p.toList b).length - 2 + 2)) : Nat) =
          (i.val + 1) % (p.toList b).length := by
        rw [Fin.val_add, Fin.val_one]
        congr 1
        omega
      simp only [getElem_toList, h1]
      have h2 := pow_mod_card_support_cycleOf_self_apply p (i.val+1) b
      rw [← length_toList] at h2
      rw [h2, pow_succ', mul_apply] }

theorem sameCycle_iterate (p : Perm D) (b : D) (i : Nat) : p.SameCycle b ((⇑p)^[i] b) := by
  induction i with
  | zero => exact SameCycle.refl _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact sameCycle_apply_right.2 ih

end Cycles

section Compass

/-- The next present direction after `j`, counterclockwise. -/
def nextDir (b : Fin 4 → Bool) (j : Fin 4) : Fin 4 :=
  if b (j+1) then j+1 else if b (j+2) then j+2 else if b (j+3) then j+3 else j

/-- The previous present direction before `j`. -/
def prevDir (b : Fin 4 → Bool) (j : Fin 4) : Fin 4 :=
  if b (j+3) then j+3 else if b (j+2) then j+2 else if b (j+1) then j+1 else j

theorem fin4_fun (b : Fin 4 → Bool) : b = ![b 0, b 1, b 2, b 3] := by
  funext j
  fin_cases j <;> rfl

theorem nextDir_pres (b : Fin 4 → Bool) (j : Fin 4) (h : b j = true) :
    b (nextDir b j) = true := by
  have key : ∀ b0 b1 b2 b3 : Bool, ∀ j : Fin 4, ![b0,b1,b2,b3] j = true →
      ![b0,b1,b2,b3] (nextDir ![b0,b1,b2,b3] j) = true := by decide
  rw [fin4_fun b] at h ⊢
  exact key _ _ _ _ j h

theorem prevDir_pres (b : Fin 4 → Bool) (j : Fin 4) (h : b j = true) :
    b (prevDir b j) = true := by
  have key : ∀ b0 b1 b2 b3 : Bool, ∀ j : Fin 4, ![b0,b1,b2,b3] j = true →
      ![b0,b1,b2,b3] (prevDir ![b0,b1,b2,b3] j) = true := by decide
  rw [fin4_fun b] at h ⊢
  exact key _ _ _ _ j h

theorem nextDir_prevDir (b : Fin 4 → Bool) (j : Fin 4) (h : b j = true) :
    nextDir b (prevDir b j) = j := by
  have key : ∀ b0 b1 b2 b3 : Bool, ∀ j : Fin 4, ![b0,b1,b2,b3] j = true →
      nextDir ![b0,b1,b2,b3] (prevDir ![b0,b1,b2,b3] j) = j := by decide
  rw [fin4_fun b] at h ⊢
  exact key _ _ _ _ j h

theorem prevDir_nextDir (b : Fin 4 → Bool) (j : Fin 4) (h : b j = true) :
    prevDir b (nextDir b j) = j := by
  have key : ∀ b0 b1 b2 b3 : Bool, ∀ j : Fin 4, ![b0,b1,b2,b3] j = true →
      prevDir ![b0,b1,b2,b3] (nextDir ![b0,b1,b2,b3] j) = j := by decide
  rw [fin4_fun b] at h ⊢
  exact key _ _ _ _ j h

/-- Iterating `nextDir` from a present direction reaches every present direction. -/
theorem nextDir_reach (b : Fin 4 → Bool) (j0 j : Fin 4) (h0 : b j0 = true) (h : b j = true) :
    ∃ i < 4, (nextDir b)^[i] j0 = j := by
  have key : ∀ b0 b1 b2 b3 : Bool, ∀ j0 j : Fin 4, ![b0,b1,b2,b3] j0 = true →
      ![b0,b1,b2,b3] j = true → ∃ i < 4, (nextDir ![b0,b1,b2,b3])^[i] j0 = j := by decide
  rw [fin4_fun b] at h0 h ⊢
  exact key _ _ _ _ j0 j h0 h

/-- With two different present directions, `nextDir` moves. -/
theorem nextDir_ne (b : Fin 4 → Bool) (j j' : Fin 4) (h : b j = true) (h' : b j' = true)
    (hne : j ≠ j') : nextDir b j ≠ j := by
  have key : ∀ b0 b1 b2 b3 : Bool, ∀ j j' : Fin 4, ![b0,b1,b2,b3] j = true →
      ![b0,b1,b2,b3] j' = true → j ≠ j' → nextDir ![b0,b1,b2,b3] j ≠ j := by decide
  rw [fin4_fun b] at h h' ⊢
  exact key _ _ _ _ j j' h h' hne

/-- A corner label that is constant across absent directions is carried from the incoming
corner `j` to the corner just before the next present direction. -/
theorem corner_nextDir {X : Type} (b : Fin 4 → Bool) (L : Fin 4 → X)
    (hL : ∀ a : Fin 4, b (a+1) = false → L a = L (a+1)) (j : Fin 4) :
    L (nextDir b j - 1) = L j := by
  have e : ∀ j : Fin 4, j+1+1 = j+2 ∧ j+2+1 = j+3 ∧ j+1-1 = j ∧ j+2-1 = j+1 ∧
      j+3-1 = j+2 ∧ j-1 = j+3 := by decide
  obtain ⟨e2, e3, s1, s2, s3, s4⟩ := e j
  have h1 := hL j
  have h2 := hL (j+1)
  have h3 := hL (j+2)
  rw [e2] at h2
  rw [e3] at h3
  unfold nextDir
  by_cases c1 : b (j+1) = true
  · rw [ite_eq_left c1, s1]
  · rw [ite_eq_right c1]
    have c1' : b (j+1) = false := by simpa using c1
    by_cases c2 : b (j+2) = true
    · rw [ite_eq_left c2, s2]
      exact (h1 c1').symm
    · rw [ite_eq_right c2]
      have c2' : b (j+2) = false := by simpa using c2
      by_cases c3 : b (j+3) = true
      · rw [ite_eq_left c3, s3]
        exact ((h1 c1').trans (h2 c2')).symm
      · rw [ite_eq_right c3, s4]
        have c3' : b (j+3) = false := by simpa using c3
        exact ((h1 c1').trans ((h2 c2').trans (h3 c3'))).symm

end Compass

end HananiTutteGenusThree.Upper
