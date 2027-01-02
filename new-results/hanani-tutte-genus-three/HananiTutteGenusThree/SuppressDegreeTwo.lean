import HananiTutteGenusThree.RotationSequence

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

/-- Suppressing a degree-two vertex by contracting its edge (a,c) replaces
the dart c at the neighboring vertex by the remaining dart b. The cyclic
order among every other retained dart is unchanged. -/
theorem suppress_degreeTwo_successor (σ : Perm D) (a b c : D)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) (h1:σ a=b) (h2:σ b=a)
    (x : D) (hxa:x≠a) (hxb:x≠b) (hxc:x≠c) :
    contractVert σ a c x=if σ x=c then b else σ x := by
  let p := σ*swap a c
  have hxc' : p x=σ x := by simp [p,mul_apply,swap_apply_of_ne_of_ne hxa hxc]
  have hne1 : σ x≠a := fun h=>hxb (σ.injective (h.trans h2.symm))
  have hne2 : σ x≠b := fun h=>hxa (σ.injective (h.trans h1.symm))
  have hp1 : p c=b := by simp [p,mul_apply,swap_apply_right,h1]
  have hq1 : isolate p a x=σ x := by rw [isolate_of_ne hxa,hxc',if_neg hne1]
  have hq2 : isolate p a c=b := by rw [isolate_of_ne hac.symm,hp1,if_neg hab.symm]
  change isolate (isolate p a) c x=_
  rw [isolate_of_ne hxc,hq1,hq2]

theorem suppress_degreeTwo_newdart (σ : Perm D) (a b c : D)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) (h1:σ a=b) (h2:σ b=a) :
    contractVert σ a c b=if σ c=c then b else σ c := by
  let p := σ*swap a c
  have hpa : p a=σ c := by simp [p,mul_apply,swap_apply_left]
  have hpb : p b=a := by simp [p,mul_apply,swap_apply_of_ne_of_ne hab.symm hbc,h2]
  have hpc : p c=b := by simp [p,mul_apply,swap_apply_right,h1]
  have hq1 : isolate p a b=σ c := by rw [isolate_of_ne hab.symm,hpb,if_pos rfl,hpa]
  have hq2 : isolate p a c=b := by rw [isolate_of_ne hac.symm,hpc,if_neg hab.symm]
  change isolate (isolate p a) c b=_
  rw [isolate_of_ne hbc,hq1,hq2]

/-- The degree-two vertex has two darts in one cycle; the adjacent dart c of
another vertex is in a distinct cycle if it is different from both. -/
theorem degreeTwo_other_cycle (σ : Perm D) (a b c : D)
    (hac:a≠c) (hbc:b≠c) (h1:σ a=b) (h2:σ b=a) : ¬σ.SameCycle a c := by
  intro h
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  have hor : ∀ k : Nat,(σ^k) a=a ∨ (σ^k) a=b := by
    intro k
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [pow_succ',mul_apply]
      rcases ih with h|h
      · exact .inr (by rw [h,h1])
      · exact .inl (by rw [h,h2])
  rcases hor k with h|h
  · exact hac (h.symm.trans hk)
  · exact hbc (h.symm.trans hk)

theorem suppress_degreeTwo_cost (P : RotationState D) (a b c : D) (he:0<P.e)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) (h1:P.σ a=b) (h2:P.σ b=a)
    (h3:P.α a=c) (h4:P.α c=a) :
    (P.contract a c).cost=P.cost := by
  exact contract_cost_eq P.σ P.α a c P.e P.r he hac
    (degreeTwo_other_cycle P.σ a b c hac hbc h1 h2) h3 h4
    (fun h=>hab (h1.symm.trans h.1).symm)

#print axioms suppress_degreeTwo_successor
#print axioms suppress_degreeTwo_newdart
#print axioms suppress_degreeTwo_cost
end HananiTutteGenusThree.RotationMinor
