module

public import TopComb.Cohomology.LieGroups.UnitarySphereHomology
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Singular

public section

/-!
# Slant products with the circle

Integration over the circle parameter of a family of maps. For families
of based loops in a group, pointwise multiplication adds their slants.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/CircleSlant.lean`.
-/

noncomputable section
namespace TopComb.Geometry.CircleSlant
open CategoryTheory MonoidalCategory ContinuousMap TauCeti Postnikov IntegralCup RegularFiber
attribute [local instance 1500] ModuleCat.instLinear
variable {X Y Z G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def circleHomeo : TopCat.sphere.{0} 1 ≃ₜ Circle :=
  Homeomorph.ulift.trans EuclideanSpace.sphereHomeomorphCircle

def generator : Homol Circle 1 :=
  induced circleHomeo.toHomotopyEquiv.toFun 1 (singularHomologyTopCatSphereGenerator ℤ 0)

/-- Slant a class pulled back along a circle family by the integral fundamental class. -/
def integrate {q : ℕ} (F : C(Circle × X,Y)) (c : IH Y (q+1)) : IH X q :=
  _root_.TopCat.singularSlant ℤ integers (_root_.TopCat.of Circle) (_root_.TopCat.of X)
    (λ_ integers).hom 1 q (q+1) (by omega) generator (pull F integers _ c)

theorem natural {q : ℕ} (F : C(Circle × X,Y)) (c : IH Y (q+1)) (g : C(Z,X)) :
    integrate (F.comp ((ContinuousMap.id Circle).prodMap g)) c = pull g integers q (integrate F c) := by
  unfold integrate
  rw [pull_comp]
  have h := _root_.TopCat.singularSlant_naturality integers
    (𝟙 (_root_.TopCat.of Circle)) (_root_.TopCat.ofHom g) (λ_ integers).hom 1 q _ (by omega) generator
    (pull F integers _ c)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

theorem postcompose {q : ℕ} (F : C(Circle × X,Y)) (g : C(Y,Z)) (c : IH Z (q+1)) :
    integrate (g.comp F) c = integrate F (pull g integers _ c) := by
  unfold integrate; rw [pull_comp]

private abbrev diag : C(Circle,Circle × Circle) := (ContinuousMap.id _).prodMk (ContinuousMap.id _)
private abbrev lft : C(Circle,Circle × Circle) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)
private abbrev rgt : C(Circle,Circle × Circle) := (ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)

private theorem diagonal (v : Homol Circle 1) :
    induced diag 1 v = induced lft 1 v + induced rgt 1 v := by
  obtain ⟨p,q,h⟩ := exists_eq_torusClass (induced diag 1 v)
  let l : C(Circle × Circle,Circle × Circle) := ContinuousMap.fst.prodMk (ContinuousMap.const _ 1)
  let r : C(Circle × Circle,Circle × Circle) := (ContinuousMap.const _ 1).prodMk ContinuousMap.snd
  have hl : induced l 1 (torusClass p q) = torusClass p 0 := singularHomologyMap_prodMk_const_torusClass p q
  have hr : induced r 1 (torusClass p q) = torusClass 0 q := by
    change singularHomologyMap ℤ 1 r _ = _
    rw [singularHomologyMap_torusClass,torusClass_def]
    congr 1
    refine HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t => ?_
    rw [Path.map_coe,Function.comp_apply,torusCurve_apply,torusCurve_apply]
    simp [r]
  rw [←h] at hl hr
  change singularHomologyMap ℤ 1 l (singularHomologyMap ℤ 1 diag v) = _ at hl
  change singularHomologyMap ℤ 1 r (singularHomologyMap ℤ 1 diag v) = _ at hr
  erw [←singularHomologyMap_comp] at hl hr
  change induced lft 1 v = _ at hl
  change induced rgt 1 v = _ at hr
  rw [h,hl,hr,torusClass_eq p q,torusClass_eq p 0,torusClass_eq 0 q]
  simp
  rfl

private theorem eval_param {P : Type} [TopologicalSpace P] {q : ℕ}
    (f : C(Circle,P)) (F : C(P × X,Y)) (c : IH Y (q+1)) :
    integrate (F.comp (f.prodMap (ContinuousMap.id X))) c =
      _root_.TopCat.singularSlant ℤ integers (_root_.TopCat.of P) (_root_.TopCat.of X)
        (λ_ integers).hom 1 q _ (by omega) (induced f 1 generator) (pull F integers _ c) := by
  unfold integrate
  rw [pull_comp]
  have h := _root_.TopCat.singularSlant_naturality integers (_root_.TopCat.ofHom f)
    (𝟙 (_root_.TopCat.of X)) (λ_ integers).hom 1 q _ (by omega) generator (pull F integers _ c)
  let v : IH X q := _root_.TopCat.singularSlant ℤ integers (_root_.TopCat.of P) (_root_.TopCat.of X)
    (λ_ integers).hom 1 q _ (by omega) (induced f 1 generator) (pull F integers _ c)
  exact h.trans (show _root_.TopCat.singularCohomologyMap (𝟙 (_root_.TopCat.of X)) q v = v by
    rw [_root_.TopCat.singularCohomologyMap_id]; rfl)

/-- Multiplication of circle families that are the identity on the basepoint
slice gives addition after integrating around the circle. -/
theorem mul {q : ℕ} (A B : C(Circle × X,G)) (a : ∀ x, A (1,x)=1) (b : ∀ x, B (1,x)=1)
    (c : IH G (q+1)) : integrate (A*B) c = integrate A c + integrate B c := by
  let F : C((Circle × Circle) × X,G) :=
    (A.comp (ContinuousMap.fst.prodMap (ContinuousMap.id X))) *
      (B.comp (ContinuousMap.snd.prodMap (ContinuousMap.id X)))
  have hd : F.comp (diag.prodMap (ContinuousMap.id X)) = A*B := rfl
  have hl : F.comp (lft.prodMap (ContinuousMap.id X)) = A := ContinuousMap.ext fun w => by
    change A w * B (1,w.2) = _; rw [b,mul_one]
  have hr : F.comp (rgt.prodMap (ContinuousMap.id X)) = B := ContinuousMap.ext fun w => by
    change A (1,w.2) * B w = _; rw [a,one_mul]
  rw [←hd,←hl,←hr,eval_param,eval_param,eval_param,diagonal]
  erw [map_add]
  rfl

end TopComb.Geometry.CircleSlant
