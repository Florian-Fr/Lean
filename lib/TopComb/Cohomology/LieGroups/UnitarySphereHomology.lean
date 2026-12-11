module

public import TopComb.Cohomology.LieGroups.LineRotationOrbit
public import TopComb.Cohomology.Integral.RegularFiber
public import TopComb.Cohomology.Projective.ProductClasses
import all TopComb.Cohomology.LieGroups.LineRotationOrbit
import all TopComb.Cohomology.LieGroups.LineRotation
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular

public section

/-!
# A top cycle for the unitary orbit map

The line rotations give an integral top cycle for the unitary orbit map
to the sphere. The product of the circle with projective space maps with
absolute degree one, so evaluation on U(n) is surjective in degree 2n−1.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/UnitarySphereHomology.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineRotation
open CategoryTheory ContinuousMap TauCeti Postnikov IntegralCup RegularFiber Set Module
attribute [local instance 1500] ModuleCat.instLinear

private theorem product_top (m : ℕ) : ∃ v : Homol (Circle × ComplexLines (m+1)) (2*m+1), v ≠ 0 := by
  let e : Circle ≃ₜ TopCat.sphere.{0} 1 := EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm
  let a := pull e.toHomotopyEquiv.toFun integers 1 (singularCohomologyTopCatSphereGenerator ℤ 0)
  have ha : pairsNonzero a := by
    apply pairsNonzero_of_pull e.symm.toHomotopyEquiv.toFun
    rw [show pull e.symm.toHomotopyEquiv.toFun integers 1 a = singularCohomologyTopCatSphereGenerator ℤ 0 by
      unfold a; rw [←pull_comp,show e.toHomotopyEquiv.toFun.comp e.symm.toHomotopyEquiv.toFun = ContinuousMap.id _ from
        ContinuousMap.ext e.apply_symm_apply]; simp [pull]]
    exact ⟨_,(singularKronecker_singularCohomologyTopCatSphereGenerator ℤ 0).trans_ne (by decide : (1:ℤ) ≠ 0)⟩
  obtain ⟨b,_,hb⟩ := projective_top m
  obtain ⟨v,hv⟩ := pairsNonzero_external (show 1+2*m=2*m+1 by omega) a _ ha hb
  exact ⟨v,fun he => hv (by rw [he]; exact map_zero _)⟩

/-- The Bott family evaluated at a unit vector has absolute degree one on
the sphere in every positive complex rank. -/
theorem orbit_top_homology (m : ℕ) (x : UnitSphere (m+1)) : Function.Bijective (induced (orbit x) (2*m+1)) := by
  let e := (ComplexProjectiveSpace.homeomorphProjectivization m).trans
    ((EuclideanSpace.equiv (Fin (m+1)) ℂ).symm.mapProjectivization)
  let : ChartedSpace (Fin m → ℂ) (ComplexLines (m+1)) := e.chartedSpace
  have : PathConnectedSpace (ComplexLines (m+1)) := e.surjective.pathConnectedSpace e.continuous
  have : Fact (finrank ℝ (ComplexEuclidean (m+1))=(2*m+1)+1) := ⟨by
    rw [←finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace_fin]; omega⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1) × (Fin m → ℂ)) (Circle × ComplexLines (m+1)) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (Fin m → ℂ) (ComplexLines (m+1))
  have hn : x.val≠0 := by
    intro h; have hn' := mem_sphere_zero_iff_norm.mp x.property; rw [h,norm_zero] at hn'; exact zero_ne_one hn'
  let L := Projectivization.mk ℂ x.val hn
  have sur : Function.Surjective (orbit x) := by
    intro y
    by_cases h : y=x
    · subst y; exact ⟨(1,L),Subtype.ext ((orbit_apply x _).trans (by simp [operator]))⟩
    · exact (unique_orbit x y h).exists
  have : PathConnectedSpace (UnitSphere (m+1)) := sur.pathConnectedSpace (orbit x).continuous
  let y : UnitSphere (m+1) := ⟨-x.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp x.property)⟩
  have hy : y≠x := by
    intro he
    apply hn
    ext j
    have ht : -(x.val j) = x.val j := congrArg (fun z : UnitSphere (m+1) => z.val j) he
    exact neg_eq_self.mp ht
  obtain ⟨w,hw,hu⟩ := unique_orbit x y hy
  have fiber : (orbit x) ⁻¹' {orbit x w} = {w} := by
    ext z; change (orbit x z=orbit x w) ↔ z=w
    rw [hw]; exact ⟨hu _,fun h => h ▸ hw⟩
  obtain ⟨v,hv⟩ := product_top m
  apply top_bijective (E := EuclideanSpace ℝ (Fin 1) × (Fin m → ℂ)) (F := EuclideanSpace ℝ (Fin (2*m+1)))
    _ (by simp) _ fiber (isOpen_compl_singleton.preimage (orbit x).continuous) (show orbit x w≠x from hw ▸ hy)
    (orbit_regular x) hv
  simp [Module.finrank_prod,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  omega

/-- Evaluation of a unitary matrix at a unit vector is surjective on
integral homology in the sphere dimension. -/
theorem evaluation_top_surjective (m : ℕ) (x : UnitSphere (m+1)) :
    Function.Surjective (induced (evaluation x) (2*m+1)) := by
  intro c
  obtain ⟨v,hv⟩ := (orbit_top_homology m x).surjective c
  refine ⟨induced (bott _) _ v,?_⟩
  have eq : induced (orbit x) (2*m+1) = induced (bott _) _ ≫ induced (evaluation x) _ := by
    change SSet.homologyMap _ _ _ = _
    rw [←SSet.homologyMap_comp,←Functor.map_comp]; rfl
  exact (ConcreteCategory.congr_hom eq v).symm.trans hv

end TopComb.Geometry.LineRotation
