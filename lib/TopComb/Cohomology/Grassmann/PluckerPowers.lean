module

public import TopComb.Cohomology.Grassmann.PluckerPullback
public import TopComb.Cohomology.Grassmann.RootSum
public import TopComb.Cohomology.Integral.CastCoefficients
public import TopComb.Cohomology.Flags.OrthogonalFlags
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Grassmann.DegreeTwo
public import TopComb.Cohomology.Integral.CoefficientChange
public import TopComb.Cohomology.Integral.Operators
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Projective.ProductClasses
public import TopComb.Cohomology.Projective.Segre
public import TopComb.Cohomology.Singular

public section

/-!
# Powers of the Plücker class

The maximal Plücker power on every ordinary complex Grassmannian and
the resulting full-dimensional vertex estimates of [2609.10402].

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannPluckerPowers.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory ContinuousMap TauCeti Postnikov IntegralCup LineConfigurations
attribute [local instance 1500] ModuleCat.instLinear

/-- An integral degree-two class pulled back along the actual Plücker
embedding has top power of infinite order. This remains true after any
injective map of abelian coefficient groups. -/
theorem complex_plucker_top_detected {r n : ℕ} (hr : 0<r) (hn : r<n) :
    ∃ h : IH (Projectivization ℂ (Segre.WedgeCoords n r)) 2,
      ∀ {M : Coeff} (g : integers ⟶ M), Function.Injective g → ∀ c : ℤ, c ≠ 0 →
        changeCoeff g _ (c • powerClass (pull (Segre.plucker n r) integers 2 h) (r*(n-r))) ≠ 0 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hn).ne'
  let s := D+1-r
  obtain ⟨x,hx⟩ := exists_root_sum_detected (r := r) (by dsimp [s]; omega : s+r=D+1)
  obtain ⟨u,hu⟩ := Segre.plucker_root_sum (by omega : 1<D+1) hr x
  refine ⟨u,fun g hg c hc hz => hx g hg c hc ?_⟩
  rw [←hu, ←powerClass_map,←map_zsmul,←change_pull,Nat.mul_comm s r]
  exact (congrArg (pull (spanPlane (D+1) r) _ _) hz).trans (map_zero _)

private theorem power_smul {X : Type} [TopologicalSpace X] (a : IH X 2) (k : ℤ) (j : ℕ) :
    powerClass (k • a) j = k^j • powerClass a j := by
  apply act_injective
  rw [act_powerClass,act_zsmul,act_zsmul,act_powerClass,zsmul_eq_mul,zsmul_eq_mul,Int.cast_pow]
  exact (Int.cast_commute k (act a)).mul_pow j

/-- Either integral generator of the target projective space gives a
Plücker class whose powers through `r*(n-r)` have infinite order, including
after any injective change of coefficients. -/
theorem plucker_generator_powers {r n : ℕ} (hr : 0<r) (hn : r<n)
    (u : IH (Projectivization ℂ (Segre.WedgeCoords n r)) 2)
    (gen : Function.Surjective (fun k : ℤ => k • u)) {M : Coeff} (g : integers ⟶ M)
    (hg : Function.Injective g) (j : ℕ) (hj : j ≤ r*(n-r)) (c : ℤ) (hc : c ≠ 0) :
    changeCoeff g _ (c • powerClass (pull (Segre.plucker n r) integers 2 u) j) ≠ 0 := by
  obtain ⟨v,hv⟩ := complex_plucker_top_detected hr hn
  obtain ⟨k,rfl⟩ := gen v
  let a := pull (Segre.plucker n r) integers 2 u
  have ht := hv g hg c hc
  change changeCoeff g _ (c • powerClass (pull (Segre.plucker n r) integers 2 (k • u)) _) ≠ 0 at ht
  have ek : pull (Segre.plucker n r) integers 2 (k • u) = k • a :=
    map_zsmul (pull (Segre.plucker n r) integers 2).hom.toAddMonoidHom k u
  rw [ek,power_smul,smul_comm c (k ^ _),map_zsmul] at ht
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hj
  have eq : c • powerClass a (r*(n-r)) =
      prod (by omega) (powerClass a q) (c • powerClass a j) := by
    apply act_injective
    rw [act_zsmul,act_powerClass,act_prod,act_zsmul,act_powerClass,act_powerClass,mul_smul_comm,←pow_add]
    rw [hq,Nat.add_comm j q]
  intro hz
  apply ht
  rw [eq,change_prod_right,hz]
  simp [cup]
  exact zsmul_zero _

/-- A primitive integral hyperplane class exists in the actual Plücker target. -/
theorem plucker_hyperplane_generator {r n : ℕ} (hr : 0<r) (hn : r<n) :
    ∃ u : IH (Projectivization ℂ (Segre.WedgeCoords n r)) 2,
      Function.Bijective (fun k : ℤ => k • u) := by
  classical
  let S := Set.powersetCard (Fin n) r
  have : Nontrivial S := Set.powersetCard.nontrivial hr (by simpa using hn)
  let d := Fintype.card S
  have hd : 1<d := Fintype.one_lt_card
  obtain ⟨L⟩ : Nonempty (Segre.WedgeCoords n r ≃ₗ[ℂ] (Fin d → ℂ)) :=
    FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr (by simp [Segre.WedgeCoords,d,S])
  let e := L.toContinuousLinearEquiv.mapProjectivization.trans (finiteGrassmannian.projectivizationHomeomorph ℂ d)
  let f := e.toHomotopyEquiv.toFun
  have : IsIso (pull f integers 2) := e.toHomotopyEquiv.isIso_singularCohomologyMap integers ℤ integers 2
  let φ := (complexGrassmannDegreeTwo (by decide : 0<1) hd integers).symm.trans (asIso (pull f integers 2)).toLinearEquiv
  refine ⟨φ 1,?_⟩
  have eq : (fun k : ℤ => k • φ 1) = φ := by
    funext k
    rw [←map_zsmul]
    exact congrArg φ (by change k * (1 : ℤ) = k; exact mul_one k)
  rw [eq]
  exact φ.bijective

/-- With characteristic-zero ring coefficients, each positive power of the
Plücker hyperplane through the rectangular exponent is nonzero. -/
theorem plucker_characteristic_zero (R : Type) [CommRing R] [CharZero R] {r n : ℕ}
    (hr : 0<r) (hn : r<n) (u : IH (Projectivization ℂ (Segre.WedgeCoords n r)) 2)
    (gen : Function.Surjective (fun k : ℤ => k • u)) (j : ℕ) (hj : j<r*(n-r)) :
    posPower (pull (Segre.plucker n r) (co R) 2 (changeCoeff (integralCastCoeff R) 2 u)) j ≠ 0 := by
  let a := pull (Segre.plucker n r) integers 2 u
  have h := plucker_generator_powers hr hn u gen (integralCastCoeff R) (integralCastCoeff_injective R)
    (j+1) (by omega) 1 one_ne_zero
  have he : powerClass a (j+1) = posPower a j := act_injective _ ((act_powerClass ..).trans (act_power ..).symm)
  rw [one_zsmul] at h
  change changeCoeff (integralCastCoeff R) _ (powerClass a (j+1)) ≠ 0 at h
  rw [he,integralCastCoeff_power] at h
  rw [change_pull]
  exact h

/-- All complex Grassmannians have a degree-two class of full cup height
over every coefficient ring of characteristic zero. -/
theorem complex_grassmannian_powers (R : Type) [CommRing R] [CharZero R] (r n : ℕ) (hrn : r ≤ n) :
    HasPower (CGr r n) R 2 (r*(n-r)) := by
  intro j hj
  have hr : 0<r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj
  have hn : r<n := by by_contra! h; simp [le_antisymm hrn h] at hj
  obtain ⟨u,hu⟩ := plucker_hyperplane_generator hr hn
  exact ⟨_,plucker_characteristic_zero R hr hn u hu.surjective j (by omega)⟩

/-- The rational complex Grassmannian input of [2609.10402] is unconditional. -/
theorem complex_grassmannian_input_verified : ComplexGrInput := complex_grassmannian_powers ℚ

end TopComb.Geometry
