module

public import TopComb.Cohomology.Grassmann.DegreeTwo
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Singular

public section

/-!
# Degree-two classes on Cartesian powers

Degree-two cohomology of a finite Cartesian power of a simply connected
space is determined by restriction to the coordinate copies of the space.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectiveProductAxes.lean`.
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory Limits AlgebraicTopology TauCeti Postnikov ContinuousMap
attribute [local instance 1500] ModuleCat.instLinear
variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- Vary just one coordinate from a fixed basepoint. -/
def axisMap (b : X) (i : Fin m) : C(X,Fin m → X) :=
  ⟨fun x j => if j=i then x else b,continuous_pi fun j => by
    by_cases h : j=i <;> simp only [h,↓reduceIte] <;> fun_prop⟩

private theorem axis_base (b : X) (i : Fin m) : axisMap b i b = fun _ => b := by
  funext j; simp [axisMap]

private theorem eval_axis (b : X) (i j : Fin m) :
    (ContinuousMap.eval j).comp (axisMap b i) =
      if j=i then ContinuousMap.id X else ContinuousMap.const X b := by
  ext x; by_cases h : j=i <;> simp [h,axisMap]

private abbrev π₂ (X : Type) [TopologicalSpace X] (b : X) := HomotopyGroup (Fin 2) X b
private abbrev Hn (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj integers).obj (_root_.TopCat.of X)

private theorem homotopy_axes (b : X) (v : π₂ (Fin m → X) (fun _ => b)) :
    v = ∏ i : Fin m, HomotopyGroup.map (axisMap b i) (axis_base b i)
      (HomotopyGroup.map (ContinuousMap.eval i) rfl v) := by
  classical
  let e := HomotopyGroup.piMulEquiv (N := Fin 2) (fun _ : Fin m => b)
  apply e.injective
  rw [map_prod]
  funext j
  rw [Finset.prod_apply,Finset.prod_eq_single j]
  · rw [HomotopyGroup.piMulEquiv_apply, HomotopyGroup.piMulEquiv_apply,
      HomotopyGroup.map_comp_apply]
    exact (HomotopyGroup.map_congr (by simp [eval_axis]) _ rfl _ |>.trans
      (HomotopyGroup.map_id_apply _)).symm
  · intro i _ hij
    rw [HomotopyGroup.piMulEquiv_apply,HomotopyGroup.map_comp_apply]
    exact (HomotopyGroup.map_congr ((eval_axis b i j).trans (ite_eq_right hij.symm)) _ rfl _).trans
      (HomotopyGroup.map_continuousMap_const_apply_eq_one _ rfl _)
  · simp

/-- A degree-two class on a finite Cartesian power of a simply connected
space vanishes if all its coordinate restrictions vanish. -/
theorem degree_two_zero_of_axes [SimplyConnectedSpace X] (b : X) (M : Coeff)
    (a : H (Fin m → X) M 2) (h : ∀ i : Fin m, pull (axisMap b i) M 2 a = 0) : a=0 := by
  let P := Fin m → X
  let pt : P := fun _ => b
  have h₁ : Subsingleton (HomotopyGroup (Fin 1) X b) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton
  have hπ : Subsingleton (FundamentalGroup P pt) :=
    ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).symm).subsingleton
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup P pt))) :=
    (Group.Abelianization.surjective_of _).subsingleton
  have : Subsingleton (Hn P 1) :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := _root_.TopCat.of P) pt).surjective.subsingleton
  have : Projective (Hn P 1) := (ModuleCat.isZero_of_subsingleton _).projective
  have conn (k : ℕ) (hk : k<2) : Subsingleton (HomotopyGroup (Fin k) P pt) := by
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero pt).1 inferInstance
    · exact HomotopyGroup.subsingleton_pi
  let κ := (_root_.TopCat.of P).singularKroneckerEquivSuccOfProjectiveHomology integers M 1
  apply κ.injective
  rw [map_zero]
  apply ModuleCat.hom_ext
  ext c
  obtain ⟨v,rfl⟩ := (HomotopyGroup.hurewiczAddEquiv (n := 0) conn).surjective c
  let η := HomotopyGroup.hurewiczIntHom P pt 1
  rw [HomotopyGroup.hurewiczAddEquiv_apply_eq_hurewiczIntHom]
  change (κ a) (η v) = 0
  have decomp : v = ∑ i : Fin m, Additive.ofMul (HomotopyGroup.map (axisMap b i) (axis_base b i)
      (HomotopyGroup.map (ContinuousMap.eval i) rfl v.toMul)) := by
    simpa only [←ofMul_prod,ofMul_toMul] using congrArg Additive.ofMul (homotopy_axes b v.toMul)
  rw [decomp,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [show η = HomotopyGroup.hurewiczIntHom P pt 1 from rfl,HomotopyGroup.hurewiczIntHom_map]
  let c := HomotopyGroup.hurewiczIntHom X b 1 (Additive.ofMul (HomotopyGroup.map (ContinuousMap.eval i) rfl v.toMul))
  have he := ConcreteCategory.congr_hom (_root_.TopCat.singularKronecker_naturality (_root_.TopCat.ofHom (axisMap b i)) ℤ 2 a) c
  change (_root_.TopCat.of X).singularKronecker ℤ 2 (pull (axisMap b i) M 2 a) c = _ at he
  rw [h i,map_zero] at he
  rw [ModuleCat.comp_apply] at he
  change (0 : Hn X 2 ⟶ M).hom c = _ at he
  rw [ModuleCat.hom_zero,LinearMap.zero_apply] at he
  simpa only [κ,_root_.TopCat.singularKroneckerEquivSuccOfProjectiveHomology_apply] using he.symm

/-- A degree-two class is the sum of the pullbacks of its axis restrictions. -/
theorem degree_two_axis_sum [SimplyConnectedSpace X] (b : X) (M : Coeff) (a : H (Fin m → X) M 2) :
    a = ∑ i, pull (ContinuousMap.eval i) M 2 (pull (axisMap b i) M 2 a) := by
  classical
  apply sub_eq_zero.mp
  apply degree_two_zero_of_axes b M
  intro j
  rw [map_sub,map_sum,Finset.sum_eq_single j]
  · rw [←pull_comp,eval_axis,ite_eq_left rfl]
    change _ - _root_.TopCat.singularCohomologyMap (𝟙 (_root_.TopCat.of X)) 2 _ = 0
    rw [_root_.TopCat.singularCohomologyMap_id]; exact sub_self _
  · intro i _ hij
    rw [←pull_comp,eval_axis,ite_eq_right hij]
    have hn : (ContinuousMap.const X b).Nullhomotopic := ⟨b,Homotopic.refl _⟩
    change _root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom (ContinuousMap.const X b)) 2 _ = 0
    rw [_root_.TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic hn (by decide : 2≠0)]
    rfl
  · simp

end TopComb.Geometry
