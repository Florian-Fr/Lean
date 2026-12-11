module

public import TopComb.Cohomology.LieGroups.CircleSlant
public import TopComb.Cohomology.LieGroups.LineRotationBlocks
public import TopComb.Cohomology.Projective.ModTwoPowers
import all TopComb.Cohomology.LieGroups.LineRotation
import all TopComb.Cohomology.LieGroups.LineRotationBlocks
import all TopComb.Cohomology.LieGroups.LineRotationOrbit
import all TopComb.Cohomology.LieGroups.CircleSlant
import all TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.LieGroups.LineRotation
public import TopComb.Cohomology.LieGroups.LineRotationOrbit
public import TopComb.Cohomology.LieGroups.UnitarySphereHomology
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular
public import TopComb.Homotopy.UnitaryStability
public import TopComb.Index.Antipodal

public section

/-!
# Odd unitary classes with power-sum slants

Integral odd unitary classes whose circle slants on projective space
are nonzero multiples of powers of its hyperplane class.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/BottPowerSum.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
open CategoryTheory MonoidalCategory ContinuousMap TauCeti Postnikov IntegralCup RegularFiber CircleSlant
attribute [local instance 1500] ModuleCat.instLinear

private theorem sphere_witness (d : ℕ) (x : UnitSphere (d+1)) :
    ∃ c : IH (Unitary (d+1)) (2*d+1), pull (bott (d+1)) integers _ c ≠ 0 := by
  let e : UnitSphere (d+1) ≃ₜ Examples.Sphere (2*d+1) := sphereHomeomorphOfFinrankEq (by
    rw [←Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]; omega)
  let h := e.trans Homeomorph.ulift.symm
  let f := h.toHomotopyEquiv.toFun
  let s := singularCohomologyTopCatSphereGenerator ℤ (2*d)
  let z := pull f integers _ s
  let G := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2*d+1)).obj integers
  let iso := _root_.TopCat.isoOfHomeo (X := _root_.TopCat.of (UnitSphere (d+1))) (Y := TopCat.sphere.{0} (2*d+1)) h
  obtain ⟨w,hw⟩ := (G.mapIso iso).toLinearEquiv.surjective (singularHomologyTopCatSphereGenerator ℤ (2*d))
  obtain ⟨v,hv⟩ := (orbit_top_homology d x).surjective w
  have pair : (_root_.TopCat.of (Circle × ComplexLines (d+1))).singularKronecker ℤ _ (pull (orbit x) integers _ z) v=1 := by
    have H := _root_.TopCat.singularKronecker_naturality (_root_.TopCat.ofHom (orbit x)) ℤ _ z
    refine (ConcreteCategory.congr_hom H v).trans ?_
    change (_root_.TopCat.of (UnitSphere (d+1))).singularKronecker ℤ _ z (induced (orbit x) _ v)=_
    rw [hv]
    refine (ConcreteCategory.congr_hom (_root_.TopCat.singularKronecker_naturality (_root_.TopCat.ofHom f) ℤ _ s) w).trans ?_
    change (TopCat.sphere (2*d+1)).singularKronecker ℤ _ s (induced f _ w) = _
    change induced f (2*d+1) w = _ at hw
    rw [hw]
    exact singularKronecker_singularCohomologyTopCatSphereGenerator ℤ _
  refine ⟨pull (evaluation x) integers _ z, fun he => ?_⟩
  rw [←pull_comp] at he
  change pull (orbit x) integers _ z=0 at he
  rw [he,map_zero] at pair
  exact (by decide : (0:ℤ)≠1) pair

private theorem slant_bottom (d : ℕ) :
    ∃ c : IH (Unitary (d+1)) (2*d+1), integrate (bott (d+1)) c ≠ 0 := by
  let x : UnitSphere (d+1) := ⟨EuclideanSpace.single 0 1,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨c,hc⟩ := sphere_witness d x
  let Y := ComplexLines (d+1)
  let e := (ComplexProjectiveSpace.homeomorphProjectivization d).trans
    ((EuclideanSpace.equiv (Fin (d+1)) ℂ).symm.mapProjectivization)
  have : IsIso (pull e.toHomotopyEquiv.toFun integers (2*d+1)) := e.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ integers _
  have sub := ModuleCat.subsingleton_of_isZero (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := d)
    integers integers (by omega : 2*d<2*d+1))
  have : Subsingleton (IH Y (2*d+1)) := (asIso (pull e.toHomotopyEquiv.toFun integers _)).toLinearEquiv.injective.subsingleton
  let f := (circleHomeo.prodCongr (Homeomorph.refl Y)).toHomotopyEquiv
  have fi : IsIso (pull f.toFun integers (2*d+1)) := f.isIso_singularCohomologyMap integers ℤ integers _
  let S := _root_.TopCat.singularCohomologySphereProdSlantEquiv integers (_root_.TopCat.of Y) (circleHomeo.symm 1) (2*d)
  let y := pull (bott (d+1)) integers _ c
  have hy : (S (pull f.toFun integers _ y)).2 = integrate (bott (d+1)) c := by
    have H := _root_.TopCat.singularSlant_naturality integers (_root_.TopCat.ofHom circleHomeo.toHomotopyEquiv.toFun)
      (𝟙 (_root_.TopCat.of Y)) (λ_ integers).hom 1 (2*d) (2*d+1) (by omega) (singularHomologyTopCatSphereGenerator ℤ 0) y
    exact H.trans (show _root_.TopCat.singularCohomologyMap (𝟙 (_root_.TopCat.of Y)) (2*d)
      (integrate (bott (d+1)) c) = _ by rw [_root_.TopCat.singularCohomologyMap_id]; rfl)
  refine ⟨c, fun hz => hc ?_⟩
  apply (asIso (pull f.toFun integers _)).toLinearEquiv.injective
  change pull f.toFun integers _ y = pull f.toFun integers _ 0
  rw [map_zero]; apply S.injective
  erw [map_zero]
  exact Prod.ext (Subsingleton.elim _ _) (hy.trans hz)

/-- In ambient complex dimension at least `d+1`, a class in degree `2d+1`
of the unitary group has nonzero integral slant along the Bott family. -/
theorem bott_slant_nonzero {d n : ℕ} (hn : d<n) :
    ∃ c : IH (Unitary n) (2*d+1), integrate (bott n) c ≠ 0 := by
  let r := n-(d+1)
  have en : r+(d+1)=n := by dsimp [r]; omega
  rw [←en]
  let j := unitaryBlockMap r (d+1)
  let f := tailLines r (d+1)
  have : IsIso (pull j integers (2*d+1)) := (unitary_blocks_connected r (d+1)).isIso_singularCohomologyMap
    ℤ ℤ integers (by omega : 2*d+1<2*(d+1))
  obtain ⟨b,hb⟩ := slant_bottom d
  obtain ⟨c,hc⟩ := (asIso (pull j integers (2*d+1))).toLinearEquiv.surjective b
  change pull j integers _ c=b at hc
  have eq : (bott (r+(d+1))).comp ((ContinuousMap.id Circle).prodMap f) = j.comp (bott (d+1)) :=
    ContinuousMap.ext fun w => rotation_block r (d+1) w.2 w.1
  refine ⟨c,fun hz => hb ?_⟩
  rw [←hc,←postcompose,←eq,natural,hz,map_zero]

/-- The detected class restricts on projective lines to a nonzero integer
multiple of the `d`-th hyperplane power. -/
theorem bott_slant_power {d n : ℕ} (hn : d<n) (u : IH (ComplexLines n) 2)
    (hu : Function.Surjective (fun k : ℤ => k • powerClass u d)) :
    ∃ (c : IH (Unitary n) (2*d+1)) (k : ℤ), k ≠ 0 ∧ integrate (bott n) c = k • powerClass u d := by
  obtain ⟨c,hc⟩ := bott_slant_nonzero hn
  obtain ⟨k,hk⟩ := hu (integrate (bott n) c)
  change k • powerClass u d = _ at hk
  exact ⟨c,k,fun he => hc (by rw [←hk,he,zero_smul]),hk.symm⟩

end TopComb.Geometry.LineRotation
