module

public import MetricReconstruction.RotationQuotientBinarySylow
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

public section

/-!
# Third integral cohomology of the binary simplex deck group
-/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian TauCeti

namespace MetricReconstruction

/-- A natural number annihilating second integral homology of a finite group also annihilates
its third cohomology with trivial integral coefficients. -/
theorem nsmul_groupCohomologyThree_eq_zero_of_nsmul_groupHomologyTwo
    (G : Type) [Group G] [Finite G] (m : ℕ)
    (hm : ∀ x : groupHomology (Rep.trivial ℤ G ℤ) 2, m • x = 0)
    (α : groupCohomology (Rep.trivial ℤ G ℤ) 3) : m • α = 0 := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  let Z := ModuleCat.of ℤ ℤ
  let X := TopCat.of (classifyingSpace G)
  let H₂ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Z).obj X
  let H₃ := ((singularChains ℤ).obj X).homology 3
  let e := (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ 3).toLinearEquiv
  let β := e.symm α
  have hβ : Nat.card G • β = 0 := by
    exact (map_nsmul e.symm (Nat.card G) α).symm.trans
      (by rw [groupCohomology.natCard_nsmul_eq_zero (n := 2), map_zero])
  let K := X.singularKronecker (R := Z) (M := Z) ℤ (2 + 1)
  have hK : K β = 0 := by
    apply ModuleCat.hom_ext
    ext x
    have hzero : Nat.card G • K β = 0 := (map_nsmul K (Nat.card G) β).symm.trans
      (hβ ▸ K.map_zero)
    have hmul : (Nat.card G : ℤ) * (K β) x = 0 := by
      have h := congrArg (fun f : H₃ ⟶ Z => f x) hzero
      change Nat.card G • (K β) x = (0 : ℤ) at h
      simpa only [nsmul_eq_mul] using h
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast (Nat.card_pos (α := G)).ne')
  obtain ⟨ξ, hξ⟩ := (X.exact_singularExtToCohomology_singularKronecker Z Z 2 β).mp hK
  have hann : (m : ℤ) ∈ Module.annihilator ℤ H₂ := Module.mem_annihilator.mpr fun x => by
    let e₂ : H₂ ≃ₗ[ℤ] groupHomology (Rep.trivial ℤ G ℤ) 2 :=
      (classifyingSpaceSingularHomologyIsoGroupHomology ℤ G 2).toLinearEquiv
    rw [Nat.cast_smul_eq_nsmul]
    apply e₂.injective
    rw [map_nsmul, hm, map_zero]
  let : Module ℤ (Ext H₂ Z 1) := Ext.instModule
  let ξ' : Ext H₂ Z 1 := ξ
  have hξzero : m • ξ' = 0 := (Nat.cast_smul_eq_nsmul ℤ m ξ').symm.trans
    (Ext.smul_eq_zero_of_mem_annihilator_left hann ξ')
  rw [← e.apply_symm_apply α]
  change m • e β = 0
  let f : Ext H₂ Z 1 →+ _ := (X.singularExtToCohomology Z Z 2).toAddMonoidHom
  let F := e.toAddEquiv.toAddMonoidHom.comp f
  have hF : F ξ' = e β := congrArg e hξ
  rw [← hF]
  exact (map_nsmul F m ξ').symm.trans ((congrArg F hξzero).trans F.map_zero)

open RegularFrame

/-- Multiplication by three kills the third integral cohomology of the binary simplex deck
groups in dimensions four and five. -/
theorem nsmul3_binarySimplexGroupThirdCohomology_eq_zero
    (n : ℕ) (hn : n = 4 ∨ n = 5) [NeZero (n + 1)]
    (α : groupCohomology (Rep.trivial ℤ (SpinSimplexGroup n).op ℤ) 3) :
    (3 : ℕ) • α = 0 := by
  let : Finite (SpinSimplexGroup n) := (finite_spinSimplexGroup n).to_subtype
  let : Finite (SpinSimplexGroup n).op := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  apply nsmul_groupCohomologyThree_eq_zero_of_nsmul_groupHomologyTwo _ _ _ α
  intro x
  let e := (rotationQuotientLowHomologyIsoBinaryGroup ℤ n 2 (by omega) le_rfl).toLinearEquiv
  have h : (3 : ℕ) • 𝟙 (((singularChains ℤ).obj
      (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 := by
    rcases hn with rfl | rfl
    · exact nsmul3_id_rotationQuotientFourSecondHomology_eq_zero
    · exact nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero
  have hw : (3 : ℕ) • e.symm x = 0 := ConcreteCategory.congr_hom h (e.symm x)
  rw [← e.apply_symm_apply x, ← map_nsmul, hw, map_zero]

end MetricReconstruction
