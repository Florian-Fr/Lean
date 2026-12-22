module

public import TopComb.Cohomology.QuaternionOperators

/-!
# Lifts on a mod-two cohomology sphere

Each translate of a cocycle has the same reduced class. Consequently each
coordinate of the quaternion differential is a boundary, modulo constants
in degree zero, as are all the positive-column restriction operators in a
single period.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler

variable {X : Type} [TopologicalSpace X] {i n : ℕ} {x y : Co X i}

theorem negligible_add (hx : negligible i x) (hy : negligible i y) : negligible i (x + y) := by
  cases i with
  | zero =>
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    exact ⟨c + d, (add_smul ..).symm⟩
  | succ i =>
    obtain ⟨v,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    exact ⟨v + w,dC_add ..⟩

theorem negligible_zero : negligible i (0 : Co X i) := by
  cases i with
  | zero => exact ⟨0,(zero_smul _ _).symm⟩
  | succ i => exact ⟨0,dC_zero⟩

theorem negligible_d (hx : negligible i x) : dC x = 0 := by
  cases i with
  | zero =>
    obtain ⟨c,rfl⟩ := hx
    exact (show dC (c • one (p := 2) (TopCat.of X)) = c • dC (one (TopCat.of X)) from
      Linear.comp_smul _ _ _ _ _ _).trans (by rw [dC_one, smul_zero])
  | succ i =>
    obtain ⟨v,rfl⟩ := hx
    exact dC_dC v

theorem negligible_off (hX : IsSphere 2 X n) (hne : i ≠ n) (hx : dC x = 0) :
    negligible i x := by
  let z := (cochains 2 (TopCat.of X)).moduleCatCyclesMk x (i+1) (by simp) hx
  have he : (cochains 2 (TopCat.of X)).iCycles i z = x := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  rw [← he,negligible_iff]
  exact hX.reduce_eq_zero_of_ne hne _

theorem negligible_sum_of_ne (hX : IsSphere 2 X n) (hx : dC x = 0) (hy : dC y = 0)
    (hx' : ¬ negligible i x) (hy' : ¬ negligible i y) : negligible i (x + y) := by
  have he : i = n := by_contra fun h => hx' (negligible_off hX h hx)
  subst i
  let C := cochains 2 (TopCat.of X)
  let u := C.moduleCatCyclesMk x (n+1) (by simp) hx
  let v := C.moduleCatCyclesMk y (n+1) (by simp) hy
  have hu : C.iCycles n u = x := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  have hv : C.iCycles n v = y := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  rw [← hu,negligible_iff] at hx'
  rw [← hv,negligible_iff] at hy'
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hx').mp hX.rank_reduced (reducedClass 2 X n v)
  have hc' : c = 1 := by
    have h : c ≠ 0 := fun h => hy' (by rw [← hc,h,zero_smul])
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) c h
  have hh : C.iCycles n (u + v) = x + y := by rw [map_add,hu,hv]; rfl
  rw [← hh,negligible_iff,map_add,←hc,hc',one_smul]
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

variable [MulAction Q X] [ContinuousConstSMul Q X]

theorem negligible_act (g : Q) (hx : negligible i x) : negligible i (actQ g x) := by
  cases i with
  | zero =>
    obtain ⟨c,rfl⟩ := hx
    refine ⟨c,?_⟩
    unfold actQ
    exact (map_smul (pullC _ 0) c _).trans (congrArg (c • ·) (pbC_one _))
  | succ i =>
    obtain ⟨v,rfl⟩ := hx
    exact ⟨actQ g v,(act_d g v).symm⟩

theorem negligible_step (hX : IsSphere 2 X n) (g : Q) (hx : dC x = 0) :
    negligible i (step g x) := by
  by_cases h : negligible i x
  · exact negligible_add h (negligible_act g h)
  refine negligible_sum_of_ne hX hx (by rw [←act_d,hx,act_zero]) h fun h' => h ?_
  have e := negligible_act g⁻¹ h'
  rwa [act_mul,inv_mul_cancel,act_one] at e

/-- The comparison with the central involution vanishes on reduced cohomology
in each of the three nonzero columns. -/
theorem negligible_restrict (hX : IsSphere 2 X n) (s : Column) (hs : s ≠ .a)
    {v : Co X i × Co X i} (hv : vertical v = 0) : negligible i (restrictQ s v) := by
  have hx : dC v.1 = 0 := congrArg Prod.fst hv
  have hy : dC v.2 = 0 := congrArg Prod.snd hv
  cases s with
  | a => contradiction
  | b => exact negligible_step hX qi hx
  | c =>
    exact negligible_add (negligible_step hX qj hx)
      (negligible_act qz (negligible_step hX qi hy))
  | d =>
    exact negligible_add (negligible_step hX qi hx)
      (negligible_step hX qi (by rw [←act_d,hx,act_zero]))

def Both (v : Co X i × Co X i) : Prop := negligible i v.1 ∧ negligible i v.2

omit [MulAction Q X] [ContinuousConstSMul Q X] in
theorem both_vertical {v : Co X i × Co X i} (hv : Both v) : vertical v = 0 :=
  Prod.ext (negligible_d hv.1) (negligible_d hv.2)

omit [MulAction Q X] [ContinuousConstSMul Q X] in
theorem exists_next (v : Co X (i+1) × Co X (i+1)) (hv : Both v) :
    ∃ w : Co X i × Co X i, vertical w = v := by
  obtain ⟨a,ha⟩ := hv.1
  obtain ⟨b,hb⟩ := hv.2
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem next_both (hX : IsSphere 2 X n) (hi : i ≠ n) (s : Column)
    {v : Co X (i+1) × Co X (i+1)} {w : Co X i × Co X i}
    (hw : vertical w = horizontal s v) : Both (horizontal s.next w) := by
  have h : vertical (horizontal s.next w) = 0 := by
    rw [vertical_horizontal,hw,(operator_identities s v).1]
  exact ⟨negligible_off hX hi (congrArg Prod.fst h),negligible_off hX hi (congrArg Prod.snd h)⟩

end TopComb.QuaternionAction
