module

public import TopComb.Cohomology.Grassmann.RootSum
public import TopComb.Cohomology.Projective.ModTwoPowers
public import TopComb.Cohomology.LieGroups.BottPowerSum
import all TopComb.Cohomology.Projective.ModTwoPowers
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Integral.Monomials
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.ProductClasses
public import TopComb.Cohomology.Singular

public section

/-!
# Hyperplane generators and their powers

An integral hyperplane generator with all its powers and their top
evaluation, and the effect of projectively linear tests on its square.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectivePowerDetection.lean`.
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory TauCeti Postnikov ContinuousMap IntegralCup
attribute [local instance 1500] ModuleCat.instLinear

theorem powerClass_zsmul {X : Type} [TopologicalSpace X] {p : ℕ} (a : IH X p) (k : ℤ) (j : ℕ) :
    powerClass (k • a) j = k^j • powerClass a j := by
  apply act_injective
  rw [act_powerClass,act_zsmul,act_zsmul,act_powerClass,zsmul_eq_mul,zsmul_eq_mul,Int.cast_pow]
  exact (Int.cast_commute k (act a)).mul_pow j

theorem powerClass_succ {X : Type} [TopologicalSpace X] {p : ℕ} (a : IH X p) (j : ℕ) :
    powerClass a (j+1) = posPower a j :=
  act_injective _ ((act_powerClass ..).trans (act_power ..).symm)

/-- In positive dimension one choice of generator has a nonzero top
Kronecker evaluation, and its powers generate all the even groups. -/
theorem projective_generator_data (d : ℕ) (hd : 0<d) :
    ∃ a : IH (ComplexLines (d+1)) 2,
      Function.Bijective (fun k : ℤ => k • a) ∧
      (∀ j, j<d → Function.Bijective (fun k : ℤ => k • powerClass a (j+1))) ∧
      powerClass a (d+1)=0 ∧ pairsNonzero (powerClass a d) := by
  obtain ⟨a,ha⟩ := euclidean_line_generators d
  have gen := ha 0 hd
  change Function.Bijective (fun k : ℤ => k • a) at gen
  have van (u : IH (ComplexLines (d+1)) 2) : powerClass u (d+1)=0 := by
    let e := (ComplexProjectiveSpace.homeomorphProjectivization d).trans ((EuclideanSpace.equiv (Fin (d+1)) ℂ).symm.mapProjectivization)
    let f := e.toHomotopyEquiv.toFun
    have : IsIso (pull f integers (2*(d+1))) := e.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ integers _
    have sub := ModuleCat.subsingleton_of_isZero
      (ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := d) integers integers (m := 2*(d+1)) (by omega))
    apply (asIso (pull f integers _)).toLinearEquiv.injective
    exact sub.elim _ _
  refine ⟨a,gen,fun j hj => by rw [powerClass_succ]; exact ha j hj,van a,?_⟩
  obtain ⟨b,_,v,hv⟩ := projective_top d
  obtain ⟨k,hk⟩ := gen.surjective b
  change k • a=b at hk
  rw [←hk,powerClass_zsmul,map_zsmul] at hv
  exact ⟨v,fun h => hv (by change k^d * (_root_.TopCat.of (ComplexLines (d+1))).singularKronecker ℤ _ (powerClass a d) v = 0; rw [h,mul_zero])⟩

/-- Pullback along a three-connected map carries a nonzero integral
degree-two class to a nonzero multiple of a chosen generator. -/
theorem projective_pull_multiple {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hf : f.IsNConnected 3) (u : IH Y 2) (hu : u≠0)
    (a : IH X 2) (ha : Function.Surjective (fun k : ℤ => k • a)) :
    ∃ k : ℤ, k≠0 ∧ pull f integers 2 u = k • a := by
  have : IsIso (pull f integers 2) := hf.isIso_singularCohomologyMap ℤ ℤ integers (by decide : 2<3)
  obtain ⟨k,hk⟩ := ha (pull f integers 2 u)
  change k • a=_ at hk
  refine ⟨k,fun he => hu ((asIso (pull f integers 2)).toLinearEquiv.injective ?_),hk.symm⟩
  change pull f integers 2 u = pull f integers 2 0
  rw [←hk,he,zero_smul,map_zero]

end TopComb.Geometry
