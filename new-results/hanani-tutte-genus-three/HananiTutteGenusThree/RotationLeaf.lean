import HananiTutteGenusThree.RotationOperations

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

theorem isolate_eq_self (p : Perm D) (a : D) (ha:p a=a) :
    isolate p a=p := by
  have hs : p.symm a=a := by calc
    p.symm a=p.symm (p a) := congrArg p.symm ha.symm
    _=a := p.symm_apply_apply a
  unfold isolate
  rw [hs]
  ext x
  simp [mul_apply,swap_apply_def]

theorem delete_leaf_cycle_counts (σ α : Perm D) (a b : D)
    (hab:a≠b) (hdiff:¬σ.SameCycle a b) (ha:α a=b) (hb:α b=a)
    (hsa:σ a=a) (hsb:σ b≠b) :
    cycleCard (deleteVert σ a b)=cycleCard σ+1 ∧
    cycleCard (deleteVert σ a b * removeRev α a b)=cycleCard (σ*α)+2 := by
  constructor
  · rw [deleteVert,isolatePair,isolate_eq_self σ a hsa,isolate_cycleCard_eq _ _ hsb]
  have ⟨hfa,hfb⟩ := removeRev_fixed α a b ha hb
  rw [deleteVert,isolatePair_mul _ _ _ _ hfa hfb]
  have hqa : (σ*removeRev α a b) a=a := by rw [mul_apply,hfa,hsa]
  have hqb : (σ*removeRev α a b) b=σ b := by rw [mul_apply,hfb]
  have hpa : (σ*α) a=σ b := by simp [mul_apply,ha]
  have hpb : (σ*α) b=a := by simp [mul_apply,hb,hsa]
  have hpnonfix : (σ*α) a≠a := by
    rw [hpa]
    intro he
    exact hab (σ.injective (he.trans hsa.symm)).symm
  have hinv : (σ*α).symm a=b := by rw [← hpb,symm_apply_apply]
  have heq : σ*removeRev α a b=isolate (σ*α) a := by
    simp [isolate,hinv,removeRev,mul_assoc]
  have h1 := isolate_cycleCard_eq (σ*α) a hpnonfix
  rw [isolatePair,isolate_eq_self _ _ hqa,isolate_cycleCard_eq _ _ (hqb ▸ hsb),heq,h1]

theorem delete_leaf_cost_eq (σ α : Perm D) (a b : D) (e r : Nat) (he:0<e)
    (hab:a≠b) (hdiff:¬σ.SameCycle a b) (ha:α a=b) (hb:α b=a)
    (hsa:σ a=a) (hsb:σ b≠b) :
    genusCost (deleteVert σ a b) (removeRev α a b) (e-1) (r+2) = genusCost σ α e r := by
  obtain ⟨h1,h2⟩ := delete_leaf_cycle_counts σ α a b hab hdiff ha hb hsa hsb
  unfold genusCost
  omega

#print axioms delete_leaf_cost_eq
end HananiTutteGenusThree.RotationMinor
