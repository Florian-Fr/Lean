module

public import TopComb.Cohomology.QuaternionCocycles

/-!
# Relative cochain lifts for the central involution

A singular cochain on an invariant subspace extends to the whole space.
Thus a cochain which restricts to a coboundary can be changed by a
coboundary to vanish on the subspace. In degree zero the same procedure
subtracts a constant.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Simplicial

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler

variable {X : Type} [TopologicalSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
    (F : SubMulAction Q X) {i : ℕ}

def incl : TopCat.of F ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def res (v : Co X i) : Co F i := pbC (incl F) v

omit [ContinuousConstSMul Q X] in
theorem res_zero : res F (0 : Co X i) = 0 := pbC_zero _

omit [ContinuousConstSMul Q X] in
theorem res_add (v w : Co X i) : res F (v + w) = res F v + res F w := pbC_add _ _ _

omit [ContinuousConstSMul Q X] in
theorem res_d (v : Co X i) : res F (dC v) = dC (res F v) := pbC_dC _ _

theorem res_act (g : Q) (v : Co X i) : res F (actQ g v) = actQ g (res F v) := by
  unfold res actQ
  rw [pbC_comp,pbC_comp]
  rfl

def resPair (v : Co X i × Co X i) : Co F i × Co F i := (res F v.1,res F v.2)

omit [ContinuousConstSMul Q X] in
theorem resPair_zero : resPair F (0 : Co X i × Co X i) = 0 := Prod.ext (res_zero F) (res_zero F)

omit [ContinuousConstSMul Q X] in
theorem resPair_vertical (v : Co X i × Co X i) :
    resPair F (vertical v) = vertical (resPair F v) := Prod.ext (res_d ..) (res_d ..)

theorem resPair_horizontal (s : Column) (v : Co X i × Co X i) :
    resPair F (horizontal s v) = horizontal s (resPair F v) := by
  cases s <;> simp only [resPair,horizontal,restrictQ,step,res_act,res_add,res_zero]

theorem res_restrict (s : Column) (v : Co X i × Co X i) :
    res F (restrictQ s v) = restrictQ s (resPair F v) := by
  cases s <;> simp only [resPair,restrictQ,step,res_act,res_add]

theorem restrict_zero (s : Column) : restrictQ s (0 : Co X i × Co X i) = 0 := by
  cases s <;> simp [restrictQ,step,act_zero]

omit [ContinuousConstSMul Q X] in
theorem res_surjective : Function.Surjective (res F (i := i)) := by
  intro v
  let f := (TopCat.toSSet.map (incl F)).app (Opposite.op ⦋i⦌)
  have hi : Function.Injective f := by
    intro x y he
    refine TauCeti.TopCat.simplexMap_injective (ContinuousMap.ext fun t => Subtype.ext ?_)
    exact congrArg (fun σ => TauCeti.TopCat.simplexMap σ t) he
  refine ⟨ofVal (Function.extend f (val v) 0), cochain_ext fun σ => ?_⟩
  rw [res,val_pbC,val_ofVal]
  exact hi.extend_apply _ _ _

omit [ContinuousConstSMul Q X] in
theorem normalize {x : Co X i} (hx : negligible i (res F x)) :
    ∃ y : Co X i, res F y = 0 ∧ dC y = dC x ∧ negligible i (x - y) := by
  have hh : ∃ z : Co X i, negligible i z ∧ res F z = res F x := by
    cases i with
    | zero =>
      obtain ⟨c,hc⟩ := hx
      refine ⟨c • one (TopCat.of X),⟨c,rfl⟩,?_⟩
      rw [hc]
      exact (map_smul (pullC (incl F) 0) c _).trans (congrArg (c • ·) (pbC_one _))
    | succ i =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨z,rfl⟩ := res_surjective F u
      exact ⟨dC z,⟨z,rfl⟩,(res_d F z).trans hu⟩
  obtain ⟨z,hz,he⟩ := hh
  refine ⟨x - z,?_,?_,?_⟩
  · exact (pbC_sub (incl F) x z).trans (sub_eq_zero.mpr he.symm)
  · rw [dC_sub,negligible_d hz,sub_zero]
  · rwa [sub_sub_cancel]

omit [ContinuousConstSMul Q X] in
theorem normalize_pair {v : Co X i × Co X i} (h : Both (resPair F v)) :
    ∃ w : Co X i × Co X i, resPair F w = 0 ∧ vertical w = vertical v := by
  obtain ⟨x,hx,hdx,-⟩ := normalize F (x := v.1) h.1
  obtain ⟨y,hy,hdy,-⟩ := normalize F (x := v.2) h.2
  exact ⟨(x,y),Prod.ext hx hy,Prod.ext hdx hdy⟩

/-- A relative staircase for the central involution. -/
def Descent (F : SubMulAction Q X) (i : ℕ) (x : Co X i) : Prop :=
  match i, x with
  | 0, x => res F x = 0 ∧ step qz x = 0
  | i + 1, x => res F x = 0 ∧ ∃ y : Co X i, dC y = step qz x ∧ Descent F i y

end TopComb.QuaternionAction
