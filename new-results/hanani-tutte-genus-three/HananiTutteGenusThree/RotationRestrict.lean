import HananiTutteGenusThree.RotationOperations

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

/-- Isolating one dart preserves exactly the old cycle relation on all other
darts. This is the basis for constructing a retained-ribbon restriction. -/
theorem isolate_sameCycle_iff (p : Perm D) (a x y : D) (hx:x≠a) (hy:y≠a) :
    (isolate p a).SameCycle x y ↔ p.SameCycle x y := by
  classical
  let q := isolate p a
  by_cases ha:p a=a
  · have hs : p.symm a=a := by
      calc p.symm a=p.symm (p a) := congrArg p.symm ha.symm
           _=a := p.symm_apply_apply a
    have he : q=p := by
      simp only [q,isolate,hs]
      ext z
      simp [mul_apply]
    rw [show isolate p a=q from rfl,he]
  have hp : label p (p.symm a)=label p a := by rw [← label_apply p (p.symm a),apply_symm_apply]
  have hinv : ∀ z, label p (q z)=label p z := by
    intro z
    change label p (p (swap a (p.symm a) z))=label p z
    rw [label_apply]
    by_cases h1:z=a
    · subst z; rw [swap_apply_left]; exact hp
    by_cases h2:z=p.symm a
    · rw [h2,swap_apply_right]; exact hp.symm
    rw [swap_apply_of_ne_of_ne h1 h2]
  let l (z : D) := if z=a then label q (p a) else label q z
  have hl : ∀ z, l (p z)=l z := by
    intro z
    by_cases hz:z=a
    · subst z
      simp [l,ha]
    by_cases hza:p z=a
    · have hzq : q z=p a := by
        change isolate p a z=p a
        rw [isolate_of_ne hz,if_pos hza]
      simp only [l,hza,ite_true,hz,ite_false]
      rw [← hzq,label_apply]
    have hzq : q z=p z := by
      change isolate p a z=p z
      rw [isolate_of_ne hz,if_neg hza]
    simp only [l,hza,hz,ite_false]
    rw [← hzq,label_apply]
  constructor
  · intro hc
    exact (label_eq_iff _ _ _).1 (invariant_cycle q (label p) hinv hc)
  · intro hc
    have he := invariant_cycle p l hl hc
    simpa only [l,hx,hy,ite_false,label_eq_iff] using he

theorem isolate_keeps_fixed (p : Perm D) (a x : D) (hx:x≠a) (h:p x=x) :
    isolate p a x=x := by rw [isolate_of_ne hx,h,if_neg hx]

/-- Deleting two darts from distinct cycles of a rotation preserves its cycle
relation on all remaining darts. -/
theorem isolatePair_sameCycle_iff (p : Perm D) (a b x y : D)
    (hxa:x≠a) (hxb:x≠b) (hya:y≠a) (hyb:y≠b) :
    (isolatePair p a b).SameCycle x y ↔ p.SameCycle x y := by
  rw [isolatePair,isolate_sameCycle_iff _ _ _ _ hxb hyb,isolate_sameCycle_iff _ _ _ _ hxa hya]

theorem isolatePair_fixed (p : Perm D) (a b : D) (hab:a≠b) :
    isolatePair p a b a=a ∧ isolatePair p a b b=b := by
  exact ⟨isolate_keeps_fixed _ _ _ hab (isolate_fixed p a),isolate_fixed _ b⟩

/-- A retained witness in the same cycle ensures an endpoint is not isolated,
provided the witnesses are distinct from the dart to be removed. -/
theorem not_fixed_of_sameCycle_ne (p : Perm D) (a x : D)
    (h:p.SameCycle a x) (hne:a≠x) : p a≠a := by
  intro he
  exact hne (h.eq_of_left he)

#print axioms isolate_sameCycle_iff
#print axioms isolatePair_sameCycle_iff
end HananiTutteGenusThree.RotationMinor
