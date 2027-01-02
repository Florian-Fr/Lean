import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option

set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace HananiTutteGenusThree.RotationMinor

open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]

abbrev Cycles (p : Perm D) := Quotient (SameCycle.setoid p)
def label (p : Perm D) (d : D) : Cycles p := Quotient.mk _ d
noncomputable def cycleCard (p : Perm D) : Nat := Nat.card (Cycles p)

theorem label_eq_iff (p : Perm D) (x y : D) :
    label p x=label p y ↔ p.SameCycle x y :=
  Quotient.eq

theorem label_apply (p : Perm D) (x : D) : label p (p x)=label p x :=
  (label_eq_iff _ _ _).2 (sameCycle_apply_left.2 (SameCycle.refl _ _))

theorem invariant_cycle {L : Type} (p : Perm D) (l : D→L)
    (hl : ∀ x, l (p x)=l x) {x y : D} (h : p.SameCycle x y) : l x=l y := by
  obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  clear hn h y
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply,hl,← ih]

def descend {L : Type} (p : Perm D) (l : D→L)
    (hl : ∀ x, l (p x)=l x) : Cycles p→L :=
  Quotient.lift l (fun _ _ h => invariant_cycle p l hl h)

theorem label_surjective (p : Perm D) : Function.Surjective (label p) :=
  fun z => Quotient.inductionOn z (fun x => ⟨x,rfl⟩)

/-- Multiplication by a transposition loses at most one permutation cycle. -/
theorem cycleCard_swap_ge (p : Perm D) (a b : D) :
    cycleCard p ≤ cycleCard (p * swap a b)+1 := by
  classical
  let q := p * swap a b
  let A := label p a
  let B := label p b
  let collapse (z : Cycles p) := if z=B then A else z
  have hab : collapse A=collapse B := by
    simp only [collapse,if_true]
    split <;> rfl
  have h : ∀ x, collapse (label p (q x))=collapse (label p x) := by
    intro x
    change collapse (label p (p (swap a b x)))=collapse (label p x)
    rw [label_apply]
    by_cases ha : x=a
    · subst x
      rw [swap_apply_left]
      exact hab.symm
    by_cases hb : x=b
    · subst x
      rw [swap_apply_right]
      exact hab
    rw [swap_apply_of_ne_of_ne ha hb]
  let f : Cycles q→Cycles p := descend q (collapse∘label p) h
  let g : Option (Cycles q)→Cycles p := fun z => z.elim B f
  have hg : Function.Surjective g := by
    intro z
    by_cases hz : z=B
    · exact ⟨none,hz.symm⟩
    obtain ⟨x,hx⟩ := label_surjective p z
    refine ⟨some (label q x),?_⟩
    change collapse (label p x)=z
    rw [hx]
    simp [collapse,hz]
  have hc := Nat.card_le_card_of_surjective g hg
  letI := Fintype.ofFinite (Cycles q)
  rw [Nat.card_eq_fintype_card (α := Option (Cycles q)), Fintype.card_option,← Nat.card_eq_fintype_card] at hc
  exact hc

/-- Isolate a point from a cycle, reconnecting its predecessor to its successor. -/
def isolate (p : Perm D) (a : D) : Perm D := p * swap a (p.symm a)

@[simp] theorem isolate_fixed (p : Perm D) (a : D) : isolate p a a=a := by
  simp [isolate,mul_apply,swap_apply_left]

theorem isolate_cycleCard_gt (p : Perm D) (a : D) (ha : p a≠a) :
    cycleCard p+1 ≤ cycleCard (isolate p a) := by
  classical
  let q := isolate p a
  have hp : label p (p.symm a)=label p a := by
    rw [← label_apply p (p.symm a),apply_symm_apply]
  have h : ∀ x, label p (q x)=label p x := by
    intro x
    change label p (p (swap a (p.symm a) x))=label p x
    rw [label_apply]
    by_cases h1 : x=a
    · subst x; rw [swap_apply_left]; exact hp
    by_cases h2 : x=p.symm a
    · rw [h2,swap_apply_right]; exact hp.symm
    rw [swap_apply_of_ne_of_ne h1 h2]
  let f : Cycles q→Cycles p := descend q (label p) h
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := label_surjective p z
    exact ⟨label q x,hx⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    have he : label q a=label q (p a) := hi (by change label p a=label p (p a); rw [label_apply])
    have hc := (label_eq_iff q _ _).1 he
    exact ha (hc.eq_of_left (isolate_fixed p a)).symm
  have hle := Nat.card_le_card_of_surjective f hf
  by_contra! hcontra
  have hb : Function.Bijective f := hf.bijective_of_nat_card_le (by
    change Nat.card (Cycles q)≤Nat.card (Cycles p)
    change Nat.card (Cycles q)<Nat.card (Cycles p)+1 at hcontra
    omega)
  exact hn hb.1

/-- Isolating a point gains exactly one cycle if that point was not fixed. -/
theorem isolate_cycleCard_eq (p : Perm D) (a : D) (ha : p a≠a) :
    cycleCard (isolate p a)=cycleCard p+1 := by
  have lo := isolate_cycleCard_gt p a ha
  have hi := cycleCard_swap_ge (isolate p a) a (p.symm a)
  have he : isolate p a * swap a (p.symm a)=p := by
    simp only [isolate,mul_assoc,swap_mul_self,mul_one]
  rw [he] at hi
  omega

#print axioms cycleCard_swap_ge
#print axioms isolate_cycleCard_eq

end HananiTutteGenusThree.RotationMinor
