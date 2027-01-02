import HananiTutteGenusThree.RotationMerge
import Mathlib.Tactic

set_option linter.deprecated false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

def isolatePair (p : Perm D) (a b : D) : Perm D := isolate (isolate p a) b

theorem isolate_of_ne {p : Perm D} {a x : D} (hxa:x≠a) :
    isolate p a x=if p x=a then p a else p x := by
  by_cases h:p x=a
  · have hx : x=p.symm a := by rw [← h,symm_apply_apply]
    rw [if_pos h,hx]
    simp [isolate,Perm.mul_apply,swap_apply_right]
  have hx : x≠p.symm a := by
    intro he
    apply h
    rw [he,apply_symm_apply]
  simp [isolate,Perm.mul_apply,swap_apply_of_ne_of_ne hxa hx,h]

theorem isolatePair_cycleCard {p : Perm D} {a b : D}
    (hab:a≠b) (ha:p a≠a) (hb:p b≠b) (hnot:¬(p a=b ∧ p b=a)) :
    cycleCard (isolatePair p a b)=cycleCard p+2 := by
  have h1 := isolate_cycleCard_eq p a ha
  have h2 : isolate p a b≠b := by
    rw [isolate_of_ne hab.symm]
    split_ifs with h
    · exact fun he => hnot ⟨he,h⟩
    · exact hb
  rw [isolatePair,isolate_cycleCard_eq _ _ h2,h1]

/-- Isolation commutes with composition on the right by a permutation fixing
the isolated point. -/
theorem isolate_mul (p q : Perm D) (a : D) (hq:q a=a) :
    isolate p a * q = isolate (p*q) a := by
  ext x
  by_cases hx:x=a
  · subst x
    simp [mul_apply,hq,isolate_fixed]
  have hqx : q x≠a := by
    intro h
    exact hx (q.injective (h.trans hq.symm))
  simp only [mul_apply,isolate_of_ne hqx,isolate_of_ne hx,hq]

theorem isolatePair_mul (p q : Perm D) (a b : D) (ha:q a=a) (hb:q b=b) :
    isolatePair p a b * q=isolatePair (p*q) a b := by
  rw [isolatePair,isolatePair,isolate_mul _ _ _ hb,isolate_mul _ _ _ ha]

def removeRev (α : Perm D) (a b : D) : Perm D := α * swap a b

theorem removeRev_fixed (α : Perm D) (a b : D) (ha:α a=b) (hb:α b=a) :
    removeRev α a b a=a ∧ removeRev α a b b=b := by
  simp [removeRev,mul_apply,swap_apply_left,swap_apply_right,ha,hb]

/-- If the reversal interchanges a,b, it commutes with their transposition. -/
theorem rev_swap_comm (α : Perm D) (a b : D) (ha:α a=b) (hb:α b=a) :
    swap a b * α = α * swap a b := by
  ext x
  by_cases hxa:x=a
  · subst x; simp [mul_apply,ha,hb,swap_apply_left,swap_apply_right]
  by_cases hxb:x=b
  · subst x; simp [mul_apply,ha,hb,swap_apply_left,swap_apply_right]
  have hx1 : α x≠a := fun he => hxb (α.injective (he.trans hb.symm))
  have hx2 : α x≠b := fun he => hxa (α.injective (he.trans ha.symm))
  simp [mul_apply,swap_apply_of_ne_of_ne hx1 hx2,swap_apply_of_ne_of_ne hxa hxb]

def deleteVert (σ : Perm D) (a b : D) : Perm D := isolatePair σ a b
def contractVert (σ : Perm D) (a b : D) : Perm D := isolatePair (σ*swap a b) a b

/-- Deleting a nonbridge edge while retaining its two positive-degree endpoints
gains two fixed darts in vertex cycles, and gains at least one face cycle.
Each fixed dart is removed from both counts in the induced active rotation. -/
theorem delete_cycle_counts (σ α : Perm D) (a b : D)
    (hab:a≠b) (hdiff:¬σ.SameCycle a b) (ha:α a=b) (hb:α b=a)
    (hsa:σ a≠a) (hsb:σ b≠b) :
    cycleCard (deleteVert σ a b)=cycleCard σ+2 ∧
    cycleCard (σ*α)+1≤cycleCard (deleteVert σ a b * removeRev α a b) := by
  have hno : ¬(σ a=b ∧ σ b=a) := fun h =>
    hdiff (h.1 ▸ sameCycle_apply_right.2 (SameCycle.refl σ a))
  constructor
  · exact isolatePair_cycleCard hab hsa hsb hno
  have ⟨hfa,hfb⟩ := removeRev_fixed α a b ha hb
  rw [deleteVert,isolatePair_mul _ _ _ _ hfa hfb]
  have hqa : (σ*removeRev α a b) a=σ a := by rw [mul_apply,hfa]
  have hqb : (σ*removeRev α a b) b=σ b := by rw [mul_apply,hfb]
  rw [isolatePair_cycleCard hab (hqa ▸ hsa) (hqb ▸ hsb) (by simpa only [hqa,hqb] using hno)]
  have hh := cycleCard_swap_ge (σ*α) a b
  rw [removeRev,← mul_assoc]
  omega

/-- Contract a nonloop edge in a component containing more than that edge.
The face permutation is unchanged before its two darts are isolated. -/
theorem contract_cycle_counts (σ α : Perm D) (a b : D)
    (hab:a≠b) (hdiff:¬σ.SameCycle a b) (ha:α a=b) (hb:α b=a)
    (hn:¬(σ a=a ∧ σ b=b)) :
    cycleCard (contractVert σ a b)=cycleCard σ+1 ∧
    cycleCard (contractVert σ a b * removeRev α a b)=cycleCard (σ*α)+2 := by
  have hsa : σ a≠b := fun h => hdiff (h ▸ sameCycle_apply_right.2 (SameCycle.refl σ a))
  have hsb : σ b≠a := fun h => hdiff (h ▸ sameCycle_apply_right.2 (SameCycle.refl σ b)).symm
  have hma : (σ*swap a b) a=σ b := by simp [mul_apply,swap_apply_left]
  have hmb : (σ*swap a b) b=σ a := by simp [mul_apply,swap_apply_right]
  have hnot : ¬((σ*swap a b) a=b ∧ (σ*swap a b) b=a) := by
    rw [hma,hmb]; tauto
  have hv := cycleCard_swap_merge σ a b hdiff
  constructor
  · rw [contractVert,isolatePair_cycleCard hab (hma ▸ hsb) (hmb ▸ hsa) hnot]
    omega
  have ⟨hfa,hfb⟩ := removeRev_fixed α a b ha hb
  rw [contractVert,isolatePair_mul _ _ _ _ hfa hfb]
  have hprod : (σ*swap a b)*removeRev α a b=σ*α := by
    calc
      (σ*swap a b)*removeRev α a b=σ*((swap a b*α)*swap a b) := by simp [removeRev,mul_assoc]
      _=σ*α := by rw [rev_swap_comm α a b ha hb,mul_assoc,swap_mul_self,mul_one]
  rw [hprod]
  have hpa : (σ*α) a=σ b := by simp [mul_apply,ha]
  have hpb : (σ*α) b=σ a := by simp [mul_apply,hb]
  exact isolatePair_cycleCard hab (hpa ▸ hsb) (hpb ▸ hsa) (by rw [hpa,hpb]; tauto)

/-- Twice the capped-ribbon genus of a connected active graph. The r isolated
inactive darts are counted in both permutation cycle counts. -/
noncomputable def genusCost (σ α : Perm D) (e r : Nat) : Int :=
    2+(e:Int)+2*(r:Int)-(cycleCard σ:Int)-(cycleCard (σ*α):Int)

theorem delete_cost_nonincrease (σ α : Perm D) (a b : D) (e r : Nat) (he:0<e)
    (hab:a≠b) (hdiff:¬σ.SameCycle a b) (ha:α a=b) (hb:α b=a)
    (hsa:σ a≠a) (hsb:σ b≠b) :
    genusCost (deleteVert σ a b) (removeRev α a b) (e-1) (r+2) ≤ genusCost σ α e r := by
  obtain ⟨h1,h2⟩ := delete_cycle_counts σ α a b hab hdiff ha hb hsa hsb
  unfold genusCost
  omega

theorem contract_cost_eq (σ α : Perm D) (a b : D) (e r : Nat) (he:0<e)
    (hab:a≠b) (hdiff:¬σ.SameCycle a b) (ha:α a=b) (hb:α b=a)
    (hn:¬(σ a=a ∧ σ b=b)) :
    genusCost (contractVert σ a b) (removeRev α a b) (e-1) (r+2) = genusCost σ α e r := by
  obtain ⟨h1,h2⟩ := contract_cycle_counts σ α a b hab hdiff ha hb hn
  unfold genusCost
  omega

#print axioms delete_cost_nonincrease
#print axioms contract_cost_eq
end HananiTutteGenusThree.RotationMinor
