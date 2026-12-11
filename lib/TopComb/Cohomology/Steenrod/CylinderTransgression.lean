module

public import TopComb.Cohomology.Steenrod.CupOneEvaluation
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular
public import TopComb.Cohomology.Steenrod.CupOne
public import TopComb.Cohomology.Steenrod.CupOneSquares
import all TopComb.Cohomology.Steenrod.CupOneEvaluation

public section

/-!
# Transgression of classes along based loop families

A based family of loops transgresses any positive-degree cohomology
class to its endpoint class on the parameter space. Normalized primitives
exist, give the same endpoint for cohomologous inputs, and commute with
restriction of the family.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/CylinderTransgression.lean`.
-/

noncomputable section
namespace TopComb.Geometry.CupOne
open CategoryTheory HomologicalComplex Postnikov TauCeti ContinuousMap
open scoped unitInterval
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y B Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace Z]

private theorem d_add {n : ℕ} (a b : Co X n) : d (a+b) = d a + d b := Preadditive.comp_add ..
private theorem res_add (f : C(X,Y)) {n : ℕ} (a b : Co Y n) :
    restrict f (a+b) = restrict f a + restrict f b := Preadditive.comp_add ..
private theorem res_zero (f : C(X,Y)) (n : ℕ) : restrict f (0 : Co Y n) = 0 := Limits.comp_zero
private theorem closed_res (f : C(X,Y)) {n : ℕ} {a : Co Y n} (h : d a=0) : d (restrict f a)=0 := by
  rw [←restrict_d,h,res_zero]

private theorem twice_class {p : ℕ} (x : Class X F p) : x+x=0 := by
  obtain ⟨a,rfl⟩ := (cochains X).moduleCat_homologyπ_surjective p x
  rw [←classOf_val,←classOf_add]
  simp only [twice,classOf_zero]

private theorem const_pull {n : ℕ} (y : Y) (x : Class Y F (n+1)) :
    pull (ContinuousMap.const X y) M _ x = 0 := by
  let pt := PUnit.{1}
  let g : C(pt,Y) := ContinuousMap.const pt y
  let h : C(X,pt) := ContinuousMap.const X PUnit.unit
  have eq : g.comp h = ContinuousMap.const X y := rfl
  have hz := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_of_contractibleSpace integers ℤ M (_root_.TopCat.of pt) (Nat.succ_ne_zero n))
  rw [←eq,pull_comp,show pull g M (n+1) x = 0 from hz.elim _ _,map_zero]

private theorem deform (f : C(I × X,Y)) :
    ((f.comp (edge X 0)).comp ContinuousMap.snd).Homotopic f := by
  refine ⟨⟨⟨fun w => f (w.1*w.2.1,w.2.2), f.continuous.comp ?_⟩,?_,?_⟩⟩
  · exact (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  · intro x; change f (0*x.1,x.2)=_; simp [edge]
  · intro x; change f (1*x.1,x.2)=_; simp

/-- Every class admits a representative and a normalized primitive along a
family that begins and ends at the basepoint. -/
theorem exists_primitive (f : C(I × X,Y)) {y : Y} (h₀ : f.comp (edge X 0) = ContinuousMap.const X y)
    (loop : f.comp (edge X 0)=f.comp (edge X 1)) {n : ℕ} (x : Class Y F (n+1)) :
    ∃ (b : Co Y (n+1)) (hb : d b=0) (_ : CylinderPrimitive f b), classOf b hb = x := by
  obtain ⟨a,ha⟩ := (cochains Y).moduleCat_homologyπ_surjective _ x
  let c := val a
  have hc : d c=0 := d_val a
  let g := ContinuousMap.const Y y
  let b := c+restrict g c
  have hb : d b=0 := by rw [show d b = _ from d_add _ _,hc,closed_res g hc,add_zero]
  have baseline : restrict (f.comp (edge X 0)) b=0 := by
    rw [res_add,←restrict_comp,h₀,show g.comp (ContinuousMap.const X y) = ContinuousMap.const X y from rfl,twice]
  have endline : restrict (f.comp (edge X 1)) b=0 := loop ▸ baseline
  have he : classOf (restrict f b) (closed_res f hb)=0 := by
    rw [←pull_classOf f b hb,←pull_homotopic (deform f) M (n+1),pull_comp,h₀,const_pull,map_zero]
  obtain ⟨w,hw⟩ := (classOf_eq_zero_iff _ _).mp he
  let w₀ := restrict (edge X 0) w
  have closed₀ : d w₀=0 := by
    rw [show d w₀ = _ from (restrict_d _ _).symm,hw,←restrict_comp,baseline]
  let v := w+restrict ContinuousMap.snd w₀
  have dv : d v=restrict f b := by rw [show d v = _ from d_add _ _,hw,closed_res _ closed₀,add_zero]
  have start : restrict (edge X 0) v=0 := by
    rw [res_add,←restrict_comp]
    have idres : restrict (ContinuousMap.snd.comp (edge X 0)) w₀ = w₀ := by
      change restrict (ContinuousMap.id X) w₀ = _
      simp [restrict]
    rw [idres,show restrict (edge X 0) w = w₀ from rfl,twice]
  refine ⟨b,hb,⟨v,dv,start,?_⟩,?_⟩
  · rw [←restrict_d,dv,←restrict_comp,endline]
  · rw [classOf_add c _ hc (closed_res g hc),←pull_classOf g c hc,const_pull,classOf_val,add_zero,ha]

namespace CylinderPrimitive
variable {n : ℕ} {f : C(I × X,Y)} {a b : Co Y (n+1)}

/-- The endpoint depends only on the input cohomology class and the loop
family, independently of the cocycles and primitives used to compute it. -/
theorem endpoint_congr (loop : f.comp (edge X 0)=f.comp (edge X 1)) (ha : d a=0) (hb : d b=0)
    (v : CylinderPrimitive f a) (w : CylinderPrimitive f b) (eq : classOf a ha = classOf b hb) :
    v.endpoint=w.endpoint := by
  let u : CylinderPrimitive f (a+b) := {
    cochain := v.cochain+w.cochain
    differential := by rw [d_add,v.differential,w.differential,res_add]
    start := by rw [res_add,v.start,w.start,add_zero]
    closedEnd := by rw [res_add,d_add,v.closedEnd,w.closedEnd,add_zero] }
  have hab : d (a+b)=0 := by rw [d_add,ha,hb,add_zero]
  have hzero : u.endpoint=0 := by
    by_contra h
    exact u.detects loop hab h (by rw [classOf_add _ _ ha hb,eq,twice_class])
  have he : u.endpoint = v.endpoint+w.endpoint := by
    unfold endpoint
    simp only [u,res_add,classOf_add _ _ v.closedEnd w.closedEnd]
  rw [he] at hzero
  exact add_right_cancel (hzero.trans (twice_class w.endpoint).symm)

/-- Restriction along a commutative square of cylinder families. -/
def along {g : C(I × B,Z)} {c : Co Z (n+1)} (w : CylinderPrimitive g c)
    (i : C(X,B)) (j : C(Y,Z)) (comm : g.comp ((ContinuousMap.id I).prodMap i) = j.comp f) :
    CylinderPrimitive f (restrict j c) where
  cochain := restrict ((ContinuousMap.id I).prodMap i) w.cochain
  differential := by rw [←restrict_d,w.differential,←restrict_comp,comm,restrict_comp]
  start := by
    rw [←restrict_comp,show ((ContinuousMap.id I).prodMap i).comp (edge X 0)=(edge B 0).comp i from rfl,
      restrict_comp,w.start,res_zero]
  closedEnd := by
    rw [←restrict_comp,show ((ContinuousMap.id I).prodMap i).comp (edge X 1)=(edge B 1).comp i from rfl,
      restrict_comp,closed_res _ w.closedEnd]

theorem endpoint_along {g : C(I × B,Z)} {c : Co Z (n+1)} (w : CylinderPrimitive g c)
    (i : C(X,B)) (j : C(Y,Z)) (comm : g.comp ((ContinuousMap.id I).prodMap i)=j.comp f) :
    (w.along i j comm).endpoint = pull i M n w.endpoint := by
  unfold endpoint
  rw [pull_classOf]
  congr 1
  change restrict (edge X 1) (restrict _ _) = restrict i (restrict (edge B 1) w.cochain)
  rw [←restrict_comp,←restrict_comp]
  rfl

end CylinderPrimitive
end TopComb.Geometry.CupOne
