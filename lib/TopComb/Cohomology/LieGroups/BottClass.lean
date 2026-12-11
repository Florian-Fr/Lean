module

public import TopComb.Cohomology.LieGroups.UnitarySphereHomology
public import TopComb.Cohomology.Projective.ModTwoPowers
public import TopComb.Cohomology.Steenrod.CupOne
import all TopComb.Cohomology.LieGroups.LineRotationOrbit
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.LieGroups.LineRotation
public import TopComb.Cohomology.LieGroups.LineRotationOrbit
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular
public import TopComb.Index.Antipodal

public section

/-!
# The Bott class on U(2)

The degree-three class on U(2) obtained from its sphere orbit pulls
back nontrivially to the circle times the projective line. This product
has exactly one nonzero mod-two class in degree three.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitaryBottClass.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
open CategoryTheory MonoidalCategory ContinuousMap TauCeti Postnikov RegularFiber CupOne
attribute [local instance 1500] ModuleCat.instLinear

theorem bott_pull_nonzero : ∃ x : Class (Unitary 2) F 3, pull (bott 2) M 3 x ≠ 0 := by
  let x : UnitSphere 2 := ⟨EuclideanSpace.single 0 1,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let e : UnitSphere 2 ≃ₜ Examples.Sphere 3 := sphereHomeomorphOfFinrankEq (by
    rw [←Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin])
  let h : UnitSphere 2 ≃ₜ TopCat.sphere.{0} 3 := e.trans Homeomorph.ulift.symm
  let f := h.toHomotopyEquiv.toFun
  let s := (singularCohomologyTopCatSphereEquiv ℤ M 2).symm (1 : F)
  let z := pull f M 3 s
  have hsur : Function.Surjective (induced f 3) := by
    let G := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj integers
    let iso := _root_.TopCat.isoOfHomeo (X := _root_.TopCat.of (UnitSphere 2)) (Y := TopCat.sphere.{0} 3) h
    exact (G.mapIso iso).toLinearEquiv.surjective
  obtain ⟨c,hc⟩ := hsur (singularHomologyTopCatSphereGenerator ℤ 2)
  obtain ⟨v,hv⟩ := (orbit_top_homology 1 x).surjective c
  have pair : (_root_.TopCat.of (Circle × ComplexLines 2)).singularKronecker ℤ 3 (pull (orbit x) M 3 z) v=1 := by
    rw [show pull (orbit x) M 3 z = _root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom (orbit x)) 3 z from rfl,
      _root_.TopCat.singularKronecker_naturality]
    change (_root_.TopCat.of (UnitSphere 2)).singularKronecker ℤ 3 z (induced (orbit x) 3 v)=_
    rw [hv]
    have H := _root_.TopCat.singularKronecker_naturality (X := _root_.TopCat.of (UnitSphere 2))
      (Y := TopCat.sphere 3) (_root_.TopCat.ofHom f) ℤ 3 s
    refine (ConcreteCategory.congr_hom H c).trans ?_
    change (TopCat.sphere 3).singularKronecker ℤ 3 s (induced f 3 c)=_
    rw [hc]
    exact singularKronecker_singularCohomologyTopCatSphereEquiv_symm ℤ M 2 _
  refine ⟨pull (evaluation x) M 3 z,fun he => ?_⟩
  rw [←pull_comp] at he
  change pull (orbit x) M 3 z=0 at he
  rw [he,map_zero] at pair
  exact (by decide : (0:F)≠1) pair

theorem bott_product_unique (a b : Class (Circle × ComplexLines 2) F 3) (ha : a≠0) (hb : b≠0) : a=b := by
  let Y := ComplexLines 2
  let z := (ComplexProjectiveSpace.homeomorphProjectivization 1).trans
    ((EuclideanSpace.equiv (Fin 2) ℂ).symm.mapProjectivization)
  have zi : IsIso (pull z.toHomotopyEquiv.toFun M 3) := z.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ M 3
  have sub := ModuleCat.subsingleton_of_isZero (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := 1)
    integers M (by decide : 2*1<3))
  have subs : Subsingleton (Class Y F 3) :=
    (asIso (pull z.toHomotopyEquiv.toFun M 3)).toLinearEquiv.injective.subsingleton
  let e : TopCat.sphere.{0} 1 ≃ₜ Circle := Homeomorph.ulift.trans EuclideanSpace.sphereHomeomorphCircle
  let g := (e.prodCongr (Homeomorph.refl Y)).toHomotopyEquiv
  have gi : IsIso (pull g.toFun M 3) := g.isIso_singularCohomologyMap integers ℤ M 3
  let S := _root_.TopCat.singularCohomologySphereProdSlantEquiv M (_root_.TopCat.of Y) (e.symm 1) 2
  let q := (asIso (pull g.toFun M 3)).toLinearEquiv.trans S
  have hinj : Function.Injective (fun c => (q c).2) := by
    intro u v h
    exact q.injective (Prod.ext (subs.elim _ _) h)
  have nz (v : Class (Circle × Y) F 3) (hv : v≠0) : (q v).2 ≠ 0 := by
    intro hh; apply hv; apply hinj; change (q v).2=(q 0).2; rw [map_zero]; exact hh
  exact hinj (projective_mod_two_unique (d := 1) (by decide) _ _ (nz a ha) (nz b hb))

end TopComb.Geometry.LineRotation
