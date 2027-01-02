import HananiTutteGenusThree.RotationMinor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.style.haveILetI false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
open scoped BigOperators
variable {D : Type} [Finite D] [DecidableEq D]

/-- On a finite cycle, invariance at every step but one implies invariance at
the last step as well. -/
theorem invariant_at_exception {L : Type} (p : Perm D) (a : D) (l : D→L)
    (h : ∀ x, p.SameCycle a x → x≠a → l (p x)=l x) : l (p a)=l a := by
  classical
  letI := Fintype.ofFinite D
  let f (x : D) : ℤ := if p.SameCycle a x ∧ l x=l a then 1 else 0
  have hi (x : D) (hx:x≠a) : f (p x)=f x := by
    by_cases hs : p.SameCycle a x
    · simp [f,sameCycle_apply_right,hs,h x hs hx]
    · simp [f,sameCycle_apply_right,hs]
  have he : ∑ x, f (p x)=∑ x, f x := Equiv.sum_comp p f
  have hs : ∑ x ∈ Finset.univ.erase a, f (p x)=∑ x ∈ Finset.univ.erase a, f x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hi x (Finset.mem_erase.1 hx).1
  have h1 := Finset.sum_erase_add (s := Finset.univ) (f := fun x => f (p x)) (Finset.mem_univ a)
  have h2 := Finset.sum_erase_add (s := Finset.univ) (f := f) (Finset.mem_univ a)
  have ha : f (p a)=f a := by omega
  simp only [f,sameCycle_apply_right,SameCycle.refl,true_and,ite_true] at ha
  by_contra hn
  simp [hn] at ha

theorem cycleCard_swap_merge (p : Perm D) (a b : D) (h : ¬ p.SameCycle a b) :
    cycleCard (p * swap a b)+1=cycleCard p := by
  classical
  let q := p * swap a b
  have hab : a≠b := fun he => h (he.sameCycle p)
  have hq (x : D) (ha:x≠a) (hb:x≠b) : label q (p x)=label q x := by
    have he : q x=p x := by simp [q,mul_apply,swap_apply_of_ne_of_ne ha hb]
    rw [← he,label_apply]
  have ha : label q (p a)=label q a := by
    apply invariant_at_exception p a (label q)
    intro x hx hxa
    exact hq x hxa (fun hxb => h (hxb ▸ hx))
  have hb : label q (p b)=label q b := by
    apply invariant_at_exception p b (label q)
    intro x hx hxb
    exact hq x (fun hxa => h (hxa ▸ hx).symm) hxb
  have hab' : label q a=label q b := by
    have he : q a=p b := by simp [q,mul_apply,swap_apply_left]
    rw [← label_apply q a,he,hb]
  have hinv : ∀ x, label q (p x)=label q x := by
    intro x
    by_cases hxa:x=a
    · simpa [hxa] using ha
    by_cases hxb:x=b
    · simpa [hxb] using hb
    exact hq x hxa hxb
  let f : Cycles p→Cycles q := descend p (label q) hinv
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := label_surjective q z
    exact ⟨label p x,hx⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    exact h ((label_eq_iff p _ _).1 (hi hab'))
  have hle := Nat.card_le_card_of_surjective f hf
  have hlt : cycleCard q<cycleCard p := by
    by_contra! hh
    exact hn (hf.bijective_of_nat_card_le hh).1
  have hge := cycleCard_swap_ge p a b
  change cycleCard p≤cycleCard q+1 at hge
  change cycleCard q+1=cycleCard p
  omega

#print axioms cycleCard_swap_merge
end HananiTutteGenusThree.RotationMinor
