module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralCodimensionOne
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Orbit.Bundle
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Four
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected

public section

/-!
# Homology in codimension two of simplex rotation quotients

The sphere bundles of the compact Spin groups compute their homology near
the top degree from the product of spheres in dimension four. Transfer
then gives information about the rotation quotients and the two critical
sphere thickenings.

The rotation quotients and the critical thickenings are those of Theorem 5.4 and Remark 5.6 of M.
Adamaszek, H. Adams, F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Matrix Metric Module Set TauCeti
  TopComb TopComb.Discontinuity
open scoped ContinuousMap MonoidalCategory Quaternion

namespace TopComb.CriticalSphere

open RegularFrame

/-- The product of unit quaternion groups, with its product topology, models compact `Spin(4)`. -/
@[expose]
def spinFourQuaternionUnitaryEquiv :
    realCliffordSpinGroupZero 4 ≃ₜ* (unitary ℍ[ℝ] × unitary ℍ[ℝ]) := by
  let equiv := realSpinFourEquivQuaternionUnitaryProd.toEquiv
  have hinner : Continuous (fun s : realCliffordSpinGroupZero 4 ↦
      evenUnitaryGroupEvenPart (realCliffordForm 4 0)
        (spinGroupToEvenUnitary (realCliffordForm 4 0) s)) := by
    apply continuous_induced_rng.2
    change Continuous (fun s : realCliffordSpinGroupZero 4 ↦
      ((evenUnitaryGroupEvenPart (realCliffordForm 4 0)
        (spinGroupToEvenUnitary (realCliffordForm 4 0) s)) : CliffordAlgebra (realCliffordForm 4 0)))
    simp only [coe_evenUnitaryGroupEvenPart, coe_spinGroupToEvenUnitary_apply]
    exact continuous_subtype_val
  let _ : IsTopologicalAddGroup (CliffordAlgebra.even (realCliffordForm 4 0)) :=
    (CliffordAlgebra.even (realCliffordForm 4 0)).toSubmodule.isTopologicalAddGroup
  have hpair := realCliffordFourZeroEvenEquivQuaternionProd.toLinearMap.continuous_of_finiteDimensional.comp
    hinner
  have h : Continuous equiv := by
    apply Continuous.prodMk
    · apply continuous_induced_rng.2
      change Continuous (fun s : realCliffordSpinGroupZero 4 ↦
        ((realSpinFourEquivQuaternionUnitaryProd s).1 : ℍ[ℝ]))
      exact hpair.fst.congr fun s => (congrArg Prod.fst
        (coe_realSpinFourEquivQuaternionUnitaryProd_apply s)).symm
    · apply continuous_induced_rng.2
      change Continuous (fun s : realCliffordSpinGroupZero 4 ↦
        ((realSpinFourEquivQuaternionUnitaryProd s).2 : ℍ[ℝ]))
      exact hpair.snd.congr fun s => (congrArg Prod.snd
        (coe_realSpinFourEquivQuaternionUnitaryProd_apply s)).symm
  exact ContinuousMulEquiv.mk realSpinFourEquivQuaternionUnitaryProd h
    (equiv.toHomeomorphOfContinuousClosed h h.isClosedMap).symm.continuous

private def spinFourQuaternionSphereHomeomorph :
    realCliffordSpinGroupZero 4 ≃ₜ sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1 :=
  spinFourQuaternionUnitaryEquiv.toHomeomorph.trans
    (Quaternion.unitaryHomeomorphSphere.prodCongr Quaternion.unitaryHomeomorphSphere)

private theorem isZero_singularHomologyField_prod (k : Type) [Field k] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (j : ℕ)
    (hz : ∀ p q, p + q = j → IsZero (((singularChains k).obj (TopCat.of X)).homology p) ∨
      IsZero (((singularChains k).obj (TopCat.of Y)).homology q)) :
    IsZero (((singularChains k).obj (TopCat.of (X × Y))).homology j) := by
  refine IsZero.of_iso ?_ (TopCat.singularHomologyKunnethUnitIso (k := k)
    (TopCat.of X) (TopCat.of Y) j).symm
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq => IsZero.eq_of_src ?_ _ _
  rcases hz p q hpq with h | h
  · change IsZero (((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{0} k))).obj
      (TopCat.of X)) at h
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight,
      h.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
  · change IsZero (((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{0} k))).obj
      (TopCat.of Y)) at h
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id,
      h.eq_of_src (𝟙 _) 0, MonoidalPreadditive.whiskerLeft_zero]

private theorem isZero_singularHomology_sphere_ne (k : Type) [Field k] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m q : ℕ}
    (hm : finrank ℝ E = m + 1) (hq : q ≠ 0) (hqm : q ≠ m) :
    IsZero (((singularChains k).obj (TopCat.of (sphere (0 : E) 1))).homology q) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of k k) hm hqm).of_iso
    ((reducedSingularHomologySuccIso (ModuleCat.of k k) q).app _).symm

/-- Over a field, the homology of the compact Spin group in dimension four is supported
in degrees zero, three, and six. -/
theorem isZero_spinFour_fieldHomology (k : Type) [Field k] {j : ℕ}
    (h₀ : j ≠ 0) (h₃ : j ≠ 3) (h₆ : j ≠ 6) :
    IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero 4))).homology j) := by
  refine (IsZero.of_iso ?_
    (spinFourQuaternionSphereHomeomorph.toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of k k) j))
  apply isZero_singularHomologyField_prod
  intro a b hab
  by_cases ha : a = 0 ∨ a = 3
  · right
    exact isZero_singularHomology_sphere_ne k (show finrank ℝ ℍ[ℝ] = 3 + 1 from
      Quaternion.finrank_eq_four) (by omega) (by omega)
  · left
    exact isZero_singularHomology_sphere_ne k (show finrank ℝ ℍ[ℝ] = 3 + 1 from
      Quaternion.finrank_eq_four) (by omega) (by omega)

/-- The two stereographic charts of the Spin orbit sphere give an open cover by spaces
homotopy equivalent to the fiber. Their intersection is homotopy equivalent to the
product of the equator and the fiber. -/
theorem exists_spinOrbitHomotopyCover (n : ℕ) :
    ∃ U V : Set (realCliffordSpinGroupZero (n + 2)),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
        Nonempty (U ≃ₕ realCliffordSpinGroupZero (n + 1)) ∧
        Nonempty (V ≃ₕ realCliffordSpinGroupZero (n + 1)) ∧
        Nonempty ((U ∩ V : Set (realCliffordSpinGroupZero (n + 2))) ≃ₕ
          TopCat.sphere.{0} n × realCliffordSpinGroupZero (n + 1)) := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let F := realCliffordSpinGroupZero (n + 1)
  let K := realCliffordSpinGroupZero (n + 2)
  let B := realCliffordUnitLevel (n + 2)
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let p : C(K, B) := realCliffordSpinOrbitMap (n + 2) (realCliffordSpinLastUnit (n + 1))
  let x : B := p 1
  let g := realCliffordUnitLevelHomeomorphSphere (n + 2)
  let v : sphere (0 : E) 1 := g x
  have hg (u : B) : g (realCliffordUnitLevelAntipode u) = -g u := by
    apply Subtype.ext
    simp only [g, coe_realCliffordUnitLevelHomeomorphSphere_apply,
      coe_realCliffordUnitLevelAntipode, coe_neg_sphere, map_neg]
  let A : Set B := g ⁻¹' {-v}ᶜ
  let C : Set B := g ⁻¹' {v}ᶜ
  let U : Set K := p ⁻¹' A
  let V : Set K := p ⁻¹' C
  have hU : IsOpen U := (isOpen_compl_singleton.preimage g.continuous).preimage p.continuous
  have hV : IsOpen V := (isOpen_compl_singleton.preimage g.continuous).preimage p.continuous
  have hUV : U ∪ V = univ := by
    have : HasUniqueDiv E := .of_isTorsionFree ℝ E
    change p ⁻¹' (g ⁻¹' {-v}ᶜ) ∪ p ⁻¹' (g ⁻¹' {v}ᶜ) = univ
    rw [← preimage_union, ← preimage_union, union_comm ({-v}ᶜ : Set (sphere (0 : E) 1)),
      compl_singleton_union_compl_singleton_neg one_ne_zero v, preimage_univ, preimage_univ]
  obtain ⟨e, he⟩ := exists_realCliffordSpinOrbitTrivialization (n + 1) x
  obtain ⟨e', he'⟩ := exists_realCliffordSpinOrbitTrivialization (n + 1) (realCliffordUnitLevelAntipode x)
  have hA : A ⊆ e.baseSet := by
    rw [he]
    intro u hu
    change g u ∉ {-v} at hu
    intro h
    exact hu (Set.mem_singleton_iff.mpr ((congrArg g (Set.mem_singleton_iff.mp h)).trans (hg x)))
  have hC : C ⊆ e'.baseSet := by
    rw [he']
    intro u hu
    change g u ∉ {v} at hu
    intro h
    exact hu (Set.mem_singleton_iff.mpr (by
      rw [Set.mem_singleton_iff.mp h, hg, hg, neg_neg]))
  let gA : A ≃ₜ ({-v}ᶜ : Set (sphere (0 : E) 1)) := g.subtype fun _ => Iff.rfl
  let gC : C ≃ₜ ({v}ᶜ : Set (sphere (0 : E) 1)) := g.subtype fun _ => Iff.rfl
  let eu : U ≃ₕ F := (e.preimageHomeomorph hA).toHomotopyEquiv.trans
    ((Homeomorph.prodComm A F).toHomotopyEquiv.trans (by
      let : ContractibleSpace ({-v}ᶜ : Set (sphere (0 : E) 1)) :=
        contractibleSpace_sphere_compl_singleton (-v)
      let : ContractibleSpace A := gA.contractibleSpace
      exact ContinuousMap.HomotopyEquiv.prodContractible F A))
  let ev : V ≃ₕ F := (e'.preimageHomeomorph hC).toHomotopyEquiv.trans
    ((Homeomorph.prodComm C F).toHomotopyEquiv.trans (by
      let : ContractibleSpace ({v}ᶜ : Set (sphere (0 : E) 1)) :=
        contractibleSpace_sphere_compl_singleton v
      let : ContractibleSpace C := gC.contractibleSpace
      exact ContinuousMap.HomotopyEquiv.prodContractible F C))
  let Eq := (ℝ ∙ (v : E))ᗮ
  let EqSphere := sphere (0 : Eq) 1
  let gAC : (A ∩ C : Set B) ≃ₜ ({-v}ᶜ ∩ {v}ᶜ : Set (sphere (0 : E) 1)) :=
    (Homeomorph.setCongr (preimage_inter.symm)).trans (g.subtype fun _ => Iff.rfl)
  let eqe : (U ∩ V : Set K) ≃ₕ EqSphere × F :=
    (e.preimageHomeomorph (inter_subset_left.trans hA)).toHomotopyEquiv.trans
      ((gAC.toHomotopyEquiv.trans ((Homeomorph.setCongr (inter_comm _ _)).toHomotopyEquiv.trans
        (equatorHomotopyEquiv v))).prodCongr (ContinuousMap.HomotopyEquiv.refl F))
  have hEq : finrank ℝ Eq = n + 1 := by
    let : Fact (finrank ℝ E = (n + 1) + 1) := ⟨by simp [E]⟩
    exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere v)
  let heq : EqSphere ≃ₜ TopCat.sphere.{0} n :=
    (sphereHomeomorphOfFinrankEq (hEq.trans
      (finrank_euclideanSpace_ulift_fin.{0} (n + 1)).symm)).trans
      (diskBoundaryHomeomorph (n + 1)).symm
  exact ⟨U, V, hU, hV, hUV, ⟨eu⟩, ⟨ev⟩, ⟨eqe.trans
    (heq.toHomotopyEquiv.prodCongr (ContinuousMap.HomotopyEquiv.refl F))⟩⟩

set_option maxHeartbeats 600000 in
/-- The field homology of the next Spin group vanishes if the fiber vanishes in the
chosen degree and its homology with the equator vanishes in the preceding degree.
The two possible equator contributions use fiber degrees `b` and `b - n`. -/
theorem isZero_spinFieldHomology_sphereStep (k : Type) [Field k] (n b : ℕ)
    (hF : IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology
      (b + 1)))
    (hI : ∀ a c, a + c = b → (a = 0 ∨ a = n) →
      IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology c)) :
    IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero (n + 2)))).homology
      (b + 1)) := by
  obtain ⟨U, V, hU, hV, hUV, ⟨eu⟩, ⟨ev⟩, ⟨euv⟩⟩ := exists_spinOrbitHomotopyCover n
  let F := realCliffordSpinGroupZero (n + 1)
  let R := ModuleCat.of k k
  have hprod : IsZero (((singularChains k).obj (TopCat.of (TopCat.sphere.{0} n × F))).homology b) := by
    apply isZero_singularHomologyField_prod
    intro a c hac
    by_cases ha : a = 0 ∨ a = n
    · exact Or.inr (hI a c hac ha)
    · left
      let e := (diskBoundaryHomeomorph (n + 1)).toHomotopyEquiv
      exact (isZero_singularHomology_sphere_ne k (finrank_euclideanSpace_ulift_fin.{0} (n + 1))
        (by omega : a ≠ 0) (by omega : a ≠ n)).of_iso (e.singularHomologyIso R a)
  have hzu := hF.of_iso (eu.singularHomologyIso R (b + 1))
  have hzv := hF.of_iso (ev.singularHomologyIso R (b + 1))
  have hze := hprod.of_iso (euv.singularHomologyIso R b)
  exact (TopCat.mayerVietoris_exact₃ (X := TopCat.of (realCliffordSpinGroupZero (n + 2)))
    R hU hV hUV (b + 1) b rfl).isZero_of_both_isZero
    ((biprod_isZero_iff _ _).mpr ⟨hzu, hzv⟩) hze

private theorem isZero_spinFieldHomology_high_step (k : Type) [Field k] (n : ℕ) (hn : 3 ≤ n)
    (ih : ∀ j, (n + 1).choose 2 - 2 ≤ j → j ≠ (n + 1).choose 2 →
      IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology j))
    (j : ℕ) (hj : (n + 2).choose 2 - 2 ≤ j) (hj' : j ≠ (n + 2).choose 2) :
    IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero (n + 2)))).homology j) := by
  have hd : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
    rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1,
      Nat.choose_one_right, Nat.add_comm]
  have hdim : 6 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  have hj₁ : j - 1 + 1 = j := by omega
  rw [← hj₁]
  exact isZero_spinFieldHomology_sphereStep k n (j - 1) (ih _ (by omega) (by omega))
    (fun _ _ _ _ => ih _ (by omega) (by omega))

/-- With field coefficients, homology of the compact Spin group in the two degrees below the
top and in every degree above the top vanishes. -/
theorem isZero_spinFieldHomology_high (k : Type) [Field k] (n : ℕ) (hn : 3 ≤ n)
    (j : ℕ) (hj : (n + 1).choose 2 - 2 ≤ j) (hj' : j ≠ (n + 1).choose 2) :
    IsZero (((singularChains k).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology j) := by
  induction n, hn using Nat.le_induction generalizing j with
  | base =>
    change 4 ≤ j at hj
    exact isZero_spinFour_fieldHomology k (by omega) (by omega) hj'
  | succ n hn ih =>
    exact isZero_spinFieldHomology_high_step k n hn ih j hj hj'

private abbrev modPrimeCoefficients (p : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ModuleCat.shortComplexOfCompEqZero
    (p • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (Int.castAddHom (ZMod p)).toIntLinearMap (by
      apply LinearMap.ext
      intro x
      change ((p • x : ℤ) : ZMod p) = 0
      simp)

private theorem modPrimeCoefficients_shortExact (p : ℕ) (hp : p ≠ 0) :
    (modPrimeCoefficients p).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ZMod.intCast_surjective
  · intro x
    change (↑(x : ℤ) : ZMod p) = 0 ↔ ∃ y : ℤ, p • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((p : ℤ) ∣ x) ↔ ∃ y : ℤ, (p : ℤ) * y = x
    constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, hy.symm⟩
  · intro x y h
    change (p : ℤ) * (x : ℤ) = p * (y : ℤ) at h
    exact mul_left_cancel₀ (by exact_mod_cast hp) h

/-- Singular homology over `ZMod p`, restricted to integral scalars, computes singular homology
formed in integral modules with coefficients `ZMod p`. -/
def singularHomologyRestrictModPrimeIso (X : TopCat.{0}) (p j : ℕ) :
    (ModuleCat.restrictScalars (Int.castRingHom (ZMod p))).obj
      (((singularChains (ZMod p)).obj X).homology j) ≅
      ((singularHomologyFunctor _ j).obj (ModuleCat.of ℤ (ZMod p))).obj X := by
  let R := ModuleCat.of (ZMod p) (ZMod p)
  let F : ModuleCat.{0} (ZMod p) ⥤ ModuleCat.{0} ℤ :=
    ModuleCat.restrictScalars (Int.castRingHom (ZMod p))
  let C := (TopCat.toSSet.obj X).chainComplex R
  let e : F.obj R ≃ₗ[ℤ] ZMod p := {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun z x => by
      let y : ZMod p := x
      change (↑z : ZMod p) * y = z • y
      rw [← Int.cast_smul_eq_zsmul (R := ZMod p), smul_eq_mul] }
  exact ((C.sc j).mapHomologyIso F).symm ≪≫
    HomologicalComplex.homologyMapIso ((SSet.chainComplexFunctorObjCompMapIso F R).app
      (TopCat.toSSet.obj X)) j ≪≫
    (((singularHomologyFunctor _ j).mapIso e.toModuleIso).app X)

/-- If next-degree homology vanishes over every prime field, multiplication by any positive
integer is injective on the given integral homology group. -/
theorem injective_nsmul_singularHomology_of_isZero_modPrime (X : TopCat.{0}) (j : ℕ)
    (hm : ∀ p : ℕ, p.Prime → IsZero (((singularChains (ZMod p)).obj X).homology (j + 1)))
    (m : ℕ) (hm' : m ≠ 0) :
    Function.Injective fun x : ((singularChains ℤ).obj X).homology j => m • x := by
  induction m using Nat.recOnMul with
  | zero => exact (hm' rfl).elim
  | one =>
    intro x y h
    simpa only [one_nsmul] using h
  | prime p hp =>
    let Z := ModuleCat.of ℤ ℤ
    let F := ModuleCat.restrictScalars (Int.castRingHom (ZMod p))
    let hS := modPrimeCoefficients_shortExact p hp.ne_zero
    have hz := (Functor.map_isZero F (hm p hp)).of_iso
      (singularHomologyRestrictModPrimeIso X p (j + 1)).symm
    have he : X.singularHomologyBockstein hS (j + 1) j = 0 := hz.eq_of_src _ _
    have hi : Function.Injective
        (((singularHomologyFunctor _ j).map (modPrimeCoefficients p).f).app X) := by
      apply (ModuleCat.mono_iff_injective _).mp
      exact (X.singularHomology_exact_coefficient₁ hS (j + 1) j).mono_g he
    let H := singularChainComplexFunctor (ModuleCat.{0} ℤ) ⋙
      (evaluation _ _).obj X ⋙ HomologicalComplex.homologyFunctor _ _ j
    change Function.Injective (H.map (p • 𝟙 Z)) at hi
    rw [Functor.map_nsmul, H.map_id] at hi
    exact hi
  | mul a b ha hb =>
    have ha' : a ≠ 0 := fun h => hm' (h ▸ zero_mul b)
    have hb' : b ≠ 0 := fun h => hm' (h ▸ mul_zero a)
    intro x y h
    exact ha ha' (hb hb' (by simpa only [mul_nsmul] using h))

private def codimTwo_rationalHomologyExtensionIso (X : TopCat.{0}) (j : ℕ) :
    (ModuleCat.extendScalars (Int.castRingHom ℚ)).obj (((singularChains ℤ).obj X).homology j) ≅
      ((singularChains ℚ).obj X).homology j := by
  let e := (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X)
  exact (ModuleCat.extendScalars (Int.castRingHom ℚ)).mapIso e.symm ≪≫
    (TopCat.toSSet.obj X).homologyExtendScalarsIso (Int.castRingHom ℚ) j

/-- Torsion-free integral homology vanishes in any degree in which rational homology vanishes. -/
theorem isZero_singularHomology_int_of_rational_and_nsmul_injective (X : TopCat.{0}) (j : ℕ)
    (hq : IsZero (((singularChains ℚ).obj X).homology j))
    (hmul : ∀ m : ℕ, m ≠ 0 →
      Function.Injective fun x : ((singularChains ℤ).obj X).homology j => m • x) :
    IsZero (((singularChains ℤ).obj X).homology j) := by
  let H := ((singularChains ℤ).obj X).homology j
  have h := hq.of_iso (codimTwo_rationalHomologyExtensionIso X j)
  have hQ : Subsingleton (TensorProduct ℤ ℚ H) := ModuleCat.isZero_iff_subsingleton.mp h
  have ht : IsAddTorsion H := isAddTorsion_iff_isTorsion_int.mpr <| by
    intro x
    obtain ⟨m, hm, hmx⟩ := (IsLocalizedModule.subsingleton_iff (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ H 1)).mp hQ x
    refine ⟨⟨m, hm⟩, ?_⟩
    change (m : ℤ) • x = 0
    exact (int_smul_eq_zsmul (inferInstance : Module ℤ H) m x).symm.trans hmx
  apply ModuleCat.isZero_iff_subsingleton.mpr
  suffices hz : ∀ x : H, x = 0 from ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro x
  obtain ⟨m, hm, hx⟩ := (ht x).exists_nsmul_eq_zero
  exact hmul m hm.ne' (hx.trans (nsmul_zero m).symm)

private theorem isZero_singularHomology_int_of_field (X : TopCat.{0}) (j : ℕ)
    (hq : IsZero (((singularChains ℚ).obj X).homology j))
    (hp : ∀ p : ℕ, p.Prime → IsZero (((singularChains (ZMod p)).obj X).homology (j + 1))) :
    IsZero (((singularChains ℤ).obj X).homology j) :=
  isZero_singularHomology_int_of_rational_and_nsmul_injective X j hq
    (injective_nsmul_singularHomology_of_isZero_modPrime X j hp)

/-- The compact Spin group has zero integral homology two degrees below the top. -/
theorem isZero_spinCodimensionTwoHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology
      ((n + 1).choose 2 - 2)) := by
  have hd : 6 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  apply isZero_singularHomology_int_of_field
  · exact isZero_spinFieldHomology_high ℚ n hn _ le_rfl (by omega)
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    exact isZero_spinFieldHomology_high (ZMod p) n hn _ (by omega) (by omega)

private theorem codimTwo_transfer_annihilator {A B : TopCat.{0}} {p : A ⟶ B}
    (hp : IsCoveringMap p) {d : ℕ} (hfin : ∀ b : B, Finite (p ⁻¹' {b}))
    (hcard : ∀ b : B, Nat.card (p ⁻¹' {b}) = d) (m k : ℕ)
    (hz : m • 𝟙 (((singularChains ℤ).obj A).homology k) = 0) :
    (m * d) • 𝟙 (((singularChains ℤ).obj B).homology k) = 0 := by
  let M := ModuleCat.of ℤ ℤ
  change m • 𝟙 ((TopCat.toSSet.obj A).homology M k) = 0 at hz
  let t := HomologicalComplex.homologyMap (hp.singularTransfer hfin M) k
  let f := SSet.homologyMap (TopCat.toSSet.map p) M k
  have htf : t ≫ f = d • 𝟙 _ :=
    hp.homologyMap_singularTransfer_comp_homologyMap hfin M hcard k
  have ht : m • t = 0 := calc
    m • t = t ≫ (m • 𝟙 _) := by rw [Preadditive.comp_nsmul, Category.comp_id]
    _ = 0 := by rw [hz, comp_zero]
  change (m * d) • 𝟙 ((TopCat.toSSet.obj B).homology M k) = 0
  rw [Nat.mul_comm, mul_nsmul, ← htf, ← Preadditive.nsmul_comp, ht, zero_comp]

private theorem codimTwo_annihilator_of_iso {X Y : ModuleCat ℤ} (e : X ≅ Y) (m : ℕ)
    (hz : m • 𝟙 X = 0) : m • 𝟙 Y = 0 := by
  apply (cancel_mono e.inv).mp
  rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp]
  simpa only [Preadditive.comp_nsmul, Category.comp_id, comp_zero] using
    congrArg (e.inv ≫ ·) hz

/-- The order of the binary simplex rotation group annihilates the integral homology
of the rotation quotient two degrees below the top. -/
theorem factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero (n : ℕ)
    (hn : 3 ≤ n) :
    (n + 2).factorial • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 2)) = 0 := by
  let j := (n + 1).choose 2 - 2
  let Spin := realCliffordSpinGroupZero (n + 1)
  let Base := QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)
  let K := Rotation n
  let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let p : TopCat.of Spin ⟶ TopCat.of Base :=
    TopCat.ofHom (realCliffordSpinProjectionZero (n + 1) : C(Spin, Base))
  have hp : IsCoveringMap p := isCoveringMap_realCliffordSpinProjectionZero _
  have hcard (b : Base) : Nat.card (p ⁻¹' {b}) = 2 := by
    change Nat.card (realCliffordSpinProjectionZero (n + 1) ⁻¹' {b}) = 2
    rw [coe_realCliffordSpinProjectionZero]
    exact card_fiber_realCliffordSpinDoubleCoverZero_rightHom _ b
  let hfin (b : Base) : Finite (p ⁻¹' {b} : Set Spin) :=
    Nat.finite_of_card_ne_zero (by rw [hcard b]; decide)
  have hBase := codimTwo_transfer_annihilator hp hfin hcard 1 j
    (by simpa using (isZero_spinCodimensionTwoHomology n hn).eq_of_tgt (𝟙 _) 0)
  rw [one_mul] at hBase
  have hK := codimTwo_annihilator_of_iso
    (e.toHomeomorph.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) j).symm 2 hBase
  let G := (simplexRotationGroup n).op
  let Q := SimplexRotationQuotient n
  let q : TopCat.of K ⟶ TopCat.of Q :=
    TopCat.ofHom ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  have hg : (simplexRotationGroup n : Set K).Finite := Set.finite_range (alternatingRotation n)
  let : Finite (simplexRotationGroup n) := Set.finite_coe_iff.mpr hg
  let : Finite G := Finite.of_equiv _ (simplexRotationGroup n).equivOp
  let hG : IsQuotientCoveringMap q G := (simplexRotationGroup n).isQuotientCoveringMap hg.isDiscrete
  have hcardQ : 2 * Nat.card G = (n + 2).factorial := by
    let a := alternatingRotation n
    let ea : alternatingGroup (Vertices n) ≃ simplexRotationGroup n :=
      Equiv.ofBijective a.rangeRestrict
        ⟨fun _ _ h => alternatingRotation_injective n (congrArg Subtype.val h),
          a.rangeRestrict_surjective⟩
    rw [Nat.card_congr ((simplexRotationGroup n).equivOp.symm.trans ea.symm),
      two_mul_nat_card_alternatingGroup, Nat.card_perm]
    simp [Vertices]
  rw [← hcardQ]
  exact codimTwo_transfer_annihilator hG.isCoveringMap hG.finite_fiber
    (fun b => by
      obtain ⟨a, ha⟩ := hG.surjective b
      exact Nat.card_congr (hG.fiberEquivGroup ⟨a, ha⟩)) 2 j hK

private theorem codimTwo_isZero_rat_of_annihilator (X : TopCat.{0}) {m j : ℕ}
    (hm : m ≠ 0) (hz : m • 𝟙 (((singularChains ℤ).obj X).homology j) = 0) :
    IsZero (((singularChains ℚ).obj X).homology j) := by
  let f : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ := ModuleCat.extendScalars (Int.castRingHom ℚ)
  let : f.Additive := Functor.additive_of_preserves_binary_products f
  refine IsZero.of_iso ?_ (codimTwo_rationalHomologyExtensionIso X j).symm
  have h := congrArg f.map hz
  rw [Functor.map_nsmul, f.map_id, f.map_zero] at h
  have h' := congrArg ((m : ℚ)⁻¹ • ·) h
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_zero,
    inv_mul_cancel₀ (by exact_mod_cast hm), one_smul] at h'
  rw [IsZero.iff_id_eq_zero]
  exact h'

/-- The rational homology of the simplex rotation quotient vanishes two degrees below the top. -/
theorem isZero_rotationQuotientCodimensionTwoRationalHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology
      ((n + 1).choose 2 - 2)) :=
  codimTwo_isZero_rat_of_annihilator _ (Nat.factorial_ne_zero _)
    (factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero n hn)

private theorem codimTwo_degree_eq (n : ℕ) (hn : 3 ≤ n) :
    (n + 1).choose 2 - 2 = ((n + 1).choose 2 - 3) + 1 := by
  have h : 6 ≤ (n + 1).choose 2 := Nat.choose_le_choose 2 (by omega : 4 ≤ n + 1)
  omega

/-- The order of the binary simplex rotation group annihilates integral homology
two degrees below the top for the critical geodesic thickening. -/
theorem factorial_nsmul_id_criticalGeodesicSphereCodimensionTwoHomology_eq_zero
    (n : ℕ) (hn : 3 ≤ n) :
    (n + 2).factorial • 𝟙 (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 1)) = 0 := by
  let k := (n + 1).choose 2 - 3
  have hd : (n + 1).choose 2 - 2 = k + 1 := codimTwo_degree_eq n hn
  have hj : (n + 1).choose 2 + n - 1 = k + (n + 1) + 1 := by omega
  rw [hj]
  have hz := factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero n hn
  rw [hd] at hz
  exact codimTwo_annihilator_of_iso (criticalGeodesicSphereHomologySuccIso n k).symm _ hz

/-- The order of the binary simplex rotation group annihilates integral homology
two degrees below the top for the critical chordal thickening. -/
theorem factorial_nsmul_id_criticalChordalSphereCodimensionTwoHomology_eq_zero
    (n : ℕ) (hn : 3 ≤ n) :
    (n + 2).factorial • 𝟙 (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 1)) = 0 := by
  let k := (n + 1).choose 2 - 3
  have hd : (n + 1).choose 2 - 2 = k + 1 := codimTwo_degree_eq n hn
  have hj : (n + 1).choose 2 + n - 1 = k + (n + 1) + 1 := by omega
  rw [hj]
  have hz := factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero n hn
  rw [hd] at hz
  exact codimTwo_annihilator_of_iso (criticalChordalSphereHomologySuccIso n k).symm _ hz

/-- Rational homology two degrees below the top vanishes for the critical geodesic thickening. -/
theorem isZero_criticalGeodesicSphereCodimensionTwoRationalHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 1)) :=
  codimTwo_isZero_rat_of_annihilator _ (Nat.factorial_ne_zero _)
    (factorial_nsmul_id_criticalGeodesicSphereCodimensionTwoHomology_eq_zero n hn)

/-- Rational homology two degrees below the top vanishes for the critical chordal thickening. -/
theorem isZero_criticalChordalSphereCodimensionTwoRationalHomology (n : ℕ) (hn : 3 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology ((n + 1).choose 2 + n - 1)) :=
  codimTwo_isZero_rat_of_annihilator _ (Nat.factorial_ne_zero _)
    (factorial_nsmul_id_criticalChordalSphereCodimensionTwoHomology_eq_zero n hn)

/-- The double cover by the compact Spin group induces an isomorphism on rational homology. -/
def spinRationalHomologyIsoRotation (n j : ℕ) (hn : 2 ≤ n) :
    ((singularChains ℚ).obj (TopCat.of (realCliffordSpinGroupZero (n + 1)))).homology j ≅
      ((singularChains ℚ).obj (TopCat.of (Rotation n))).homology j := by
  classical
  let Spin := realCliffordSpinGroupZero (n + 1)
  let Base := QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let : SimplyConnectedSpace Spin := simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
  let p : TopCat.of Spin ⟶ TopCat.of Base :=
    TopCat.ofHom (realCliffordSpinProjectionZero (n + 1) : C(Spin, Base))
  let G := (realCliffordSpinDoubleCoverZero (n + 1)).rightHom.ker
  let hG : IsQuotientCoveringMap p G := by
    change IsQuotientCoveringMap (realCliffordSpinProjectionZero (n + 1)) G
    rw [coe_realCliffordSpinProjectionZero]
    exact isQuotientCoveringMap_realCliffordSpinDoubleCoverZero_rightHom (n + 1)
  have hcard (b : Base) : Nat.card (p ⁻¹' {b}) = 2 := by
    change Nat.card (realCliffordSpinProjectionZero (n + 1) ⁻¹' {b}) = 2
    rw [coe_realCliffordSpinProjectionZero]
    exact card_fiber_realCliffordSpinDoubleCoverZero_rightHom _ b
  have hcardG : Nat.card G = 2 := by
    rw [← Nat.card_congr (hG.fiberEquivGroup ⟨(1 : Spin), rfl⟩)]
    exact hcard _
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [hcardG]; decide)
  let : Fintype G := Fintype.ofFinite G
  have hGtwo : Fintype.card G = 2 := (Nat.card_eq_fintype_card (α := G)).symm.trans hcardG
  let R := ModuleCat.of ℚ ℚ
  let f := SSet.homologyMap (TopCat.toSSet.map p) R j
  let transfer := hG.isCoveringMap.singularTransfer hG.finite_fiber R
  let t := HomologicalComplex.homologyMap transfer j
  have htf : t ≫ f = 2 • 𝟙 _ :=
    hG.isCoveringMap.homologyMap_singularTransfer_comp_homologyMap hG.finite_fiber R hcard j
  let act (g : G) : TopCat.of Spin ⟶ TopCat.of Spin :=
    TopCat.ofHom ⟨(g • ·), hG.continuous_const_smul g⟩
  have hact (g : G) : SSet.homologyMap (TopCat.toSSet.map (act g)) R j = 𝟙 _ := by
    let γ : Path (g : Spin) 1 := PathConnectedSpace.somePath _ _
    let H : TopCat.Homotopy (act g) (𝟙 (TopCat.of Spin)) :=
      { toFun := fun z => γ z.1 * z.2
        continuous_toFun := (γ.continuous.comp continuous_fst).mul continuous_snd
        map_zero_left := fun x => by
          change γ 0 * x = (g : Spin) * x
          rw [γ.source]
        map_one_left := fun x => by
          change γ 1 * x = x
          rw [γ.target, one_mul] }
    have h := H.congr_homologyMap_singularChainComplexFunctor R j
    rw [singularChainComplexFunctor_obj_map, singularChainComplexFunctor_obj_map] at h
    change SSet.homologyMap (TopCat.toSSet.map (act g)) R j =
      SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of Spin))) R j at h
    rwa [TopCat.toSSet.map_id, SSet.homologyMap_id] at h
  have hft : f ≫ t = 2 • 𝟙 _ := by
    change HomologicalComplex.homologyMap _ j ≫ HomologicalComplex.homologyMap _ j = _
    rw [← HomologicalComplex.homologyMap_comp, hG.chainComplexMap_comp_singularTransfer R]
    change (HomologicalComplex.homologyFunctor _ _ j).map (∑ g : G,
      SSet.chainComplexMap (TopCat.toSSet.map (act g)) R) = _
    rw [Functor.map_sum]
    change (∑ g : G, SSet.homologyMap (TopCat.toSSet.map (act g)) R j) = _
    simp only [hact, Finset.sum_const, Finset.card_univ, hGtwo]
  have hmul (V : ModuleCat ℚ) : IsIso (2 • 𝟙 V) := by
    apply CategoryTheory.Linear.isIso_of_smul_eq_id (c := (2 : ℚ)⁻¹)
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hcoef : (2 : ℚ)⁻¹ * ((2 : ℕ) : ℚ) = 1 := by norm_num
    rw [hcoef, one_smul]
  letI := hmul ((TopCat.toSSet.obj (TopCat.of Spin)).homology R j)
  letI := hmul ((TopCat.toSSet.obj (TopCat.of Base)).homology R j)
  letI : Mono f := mono_of_mono_fac hft
  letI : Epi f := epi_of_epi_fac htf
  letI : IsIso f := isIso_of_mono_of_epi f
  exact @asIso _ _ _ _ f ‹IsIso f› ≪≫
    (e.toHomeomorph.toHomotopyEquiv.singularHomologyIso R j).symm

/-- Compact `Spin(4)` is homeomorphic to a product of two three-spheres. -/
def spinFourSphereHomeomorph :
    realCliffordSpinGroupZero 4 ≃ₜ TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3 := by
  let e : sphere (0 : ℍ[ℝ]) 1 ≃ₜ TopCat.sphere.{0} 3 :=
    (sphereHomeomorphOfFinrankEq (Quaternion.finrank_eq_four.trans
      (finrank_euclideanSpace_ulift_fin.{0} 4).symm)).trans (diskBoundaryHomeomorph 4).symm
  exact spinFourQuaternionSphereHomeomorph.trans (e.prodCongr e)

private theorem finrank_spinFourRationalHomology_three :
    Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (realCliffordSpinGroupZero 4))).homology 3) =
      2 := by
  let S := TopCat.sphere.{0} 3
  let e := spinFourSphereHomeomorph.toHomotopyEquiv
  change Module.finrank ℚ (((singularHomologyFunctor _ 3).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of (realCliffordSpinGroupZero 4))) = 2
  rw [(e.singularHomologyIso (ModuleCat.of ℚ ℚ) 3).toLinearEquiv.finrank_eq]
  let R := 𝟙_ (ModuleCat.{0} ℚ)
  have hu := (((singularHomologyFunctor _ 3).mapIso (λ_ R)).app
    (S ⊗ S)).toLinearEquiv.finrank_eq
  change Module.finrank ℚ (((singularHomologyFunctor _ 3).obj R).obj (S ⊗ S)) = 2
  let : Module.Projective ℚ R := by
    change Module.Projective ℚ ℚ
    infer_instance
  let : ∀ q, Module.Free ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj R).obj S) :=
    fun q => ModuleCat.free_singularHomology_sphere R 3 q
  let : ∀ q, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj R).obj S) :=
    fun q => ModuleCat.finite_singularHomology_sphere R 3 q
  rw [← hu, TopCat.finrank_singularHomology_tensor S S R R 3]
  have hR : Module.finrank ℚ R = 1 := Module.finrank_self ℚ
  have hS (q : ℕ) :
      Module.finrank ℚ (((singularHomologyFunctor _ q).obj R).obj S) =
        (if q = 3 then 1 else 0) + if q = 0 then 1 else 0 := by
    rw [ModuleCat.finrank_singularHomology_sphere, hR]
  simp_rw [hS]
  decide

/-- For `n = 3`, the simplex rotation quotient has degree-three rational homology
of dimension two. -/
theorem finrank_rotationQuotientThreeRationalHomology_three :
    Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 3))).homology 3) =
      2 := by
  let e := spinRationalHomologyIsoRotation 3 3 (by decide) ≪≫ rotationQuotientRationalHomologyIso 3 3
  rw [← e.toLinearEquiv.finrank_eq]
  exact finrank_spinFourRationalHomology_three

/-- Extending coefficients from the integers to the rationals preserves a homology
isomorphism, including one between different degrees. -/
def rationalHomologyIsoOfIntegralIso {X Y : TopCat.{0}} {i j : ℕ}
    (e : ((singularChains ℤ).obj X).homology i ≅ ((singularChains ℤ).obj Y).homology j) :
    ((singularChains ℚ).obj X).homology i ≅ ((singularChains ℚ).obj Y).homology j :=
  (codimTwo_rationalHomologyExtensionIso X i).symm ≪≫
    (ModuleCat.extendScalars (Int.castRingHom ℚ)).mapIso e ≪≫
      codimTwo_rationalHomologyExtensionIso Y j

/-- The critical geodesic thickening of the three-sphere has degree-seven rational homology
of dimension two. -/
theorem finrank_criticalGeodesicThreeSphereRationalHomology_seven :
    Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 3))
        (Real.arccos (-1 / ((3 : ℝ) + 1))))))).homology 7) = 2 :=
  (rationalHomologyIsoOfIntegralIso
    (criticalGeodesicSphereHomologySuccIso 3 2)).toLinearEquiv.finrank_eq.trans
      finrank_rotationQuotientThreeRationalHomology_three

/-- The critical chordal thickening of the three-sphere has degree-seven rational homology
of dimension two. -/
theorem finrank_criticalChordalThreeSphereRationalHomology_seven :
    Module.finrank ℚ (((singularChains ℚ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere 3)
        (Real.sqrt (2 + 2 / ((3 : ℝ) + 1))))))).homology 7) = 2 :=
  (rationalHomologyIsoOfIntegralIso
    (criticalChordalSphereHomologySuccIso 3 2)).toLinearEquiv.finrank_eq.trans
      finrank_rotationQuotientThreeRationalHomology_three

end TopComb.CriticalSphere
