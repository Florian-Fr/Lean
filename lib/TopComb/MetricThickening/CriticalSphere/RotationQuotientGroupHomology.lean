module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientFirstHomology
public import TopComb.MetricThickening.CriticalSphere.RotationQuotientSecondHomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Sylow
import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import TauCeti.Topology.Homotopy.SerreFibration.Connected

public section

/-!
# Low-degree integral homology of the simplex rotation quotient

A diagonal quotient of the Spin cover and Milnor's universal group space compares the rotation
quotient with the classifying space of the binary simplex group. The fibers of its two
projections are respectively contractible and two-connected.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap

namespace TopComb.CriticalSphere

open RegularFrame

private def balancedProductSwap {G E X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace X]
    [MulAction G E] [MulAction G X] : BalancedProduct G E X ≃ₜ BalancedProduct G X E where
  toFun := Quotient.map Prod.swap fun a b h => by
    obtain ⟨g, hg⟩ := show a ∈ MulAction.orbit G b from h
    exact ⟨g, congrArg Prod.swap hg⟩
  invFun := Quotient.map Prod.swap fun a b h => by
    obtain ⟨g, hg⟩ := show a ∈ MulAction.orbit G b from h
    exact ⟨g, congrArg Prod.swap hg⟩
  left_inv := Quotient.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl
  continuous_toFun := (continuous_quot_mk.comp continuous_swap).quotient_lift _
  continuous_invFun := (continuous_quot_mk.comp continuous_swap).quotient_lift _

private def balancedProjection {G E B X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace X] [MulAction G E] [MulAction G X] {q : E → B}
    (c : IsQuotientCoveringMap q G) : TopCat.of (BalancedProduct G E X) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨BalancedProduct.proj X (fun g _ => c.map_smul g),
    BalancedProduct.continuous_proj X _ c.continuous⟩

private theorem balancedProjection_isNConnected {G E B X : Type} [Group G] [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace X] [MulAction G E] [MulAction G X]
    [ContinuousConstSMul G X] {q : E → B} (c : IsQuotientCoveringMap q G)
    {i : ℕ} (hX : IsNConnected i X) :
    (balancedProjection (X := X) c).hom.IsNConnected (i + 1) := by
  apply (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
    (c.mem_serreFibrations_balancedProductProj X) (i + 1)).mpr
  intro b
  obtain ⟨e, rfl⟩ := c.surjective b
  let h := c.balancedProductFiberHomeomorph X e
  have hF := h.isNConnected_space_iff.mp hX
  exact ⟨hF.nonempty, fun x k hk => (isNConnected_iff.mp hF).2 k (by omega) x⟩

/-- Below the connectivity of a quotient cover's total space plus one, its base has the
group homology of the deck group. -/
def quotientHomologyIsoGroupHomology {G E B : Type} [Group G] [TopologicalSpace E]
    [TopologicalSpace B] [MulAction G E] {q : E → B} (c : IsQuotientCoveringMap q G)
    (R : Type) [CommRing R] {i j : ℕ} (hE : IsNConnected i E) (hj : j ≤ i) :
    ((singularChains R).obj (TopCat.of B)).homology j ≅ groupHomology (Rep.trivial R G R) j := by
  let U := universalGSpace G
  let : ContinuousConstSMul G E := c.toContinuousConstSMul
  let p := balancedProjection (X := U) c
  let r := balancedProjection (X := E) (isQuotientCoveringMap_classifyingSpaceProj G)
  let H := (singularHomologyFunctor (ModuleCat.{0} R) j).obj (ModuleCat.of R R)
  have hp : p.hom.IsWeakHomotopyEquivalence := by
    apply TauCeti.TopCat.isWeakHomotopyEquivalence_of_contractible_fiber
      (c.mem_serreFibrations_balancedProductProj U)
    intro b
    obtain ⟨e, rfl⟩ := c.surjective b
    exact (c.balancedProductFiberHomeomorph U e).symm.toHomotopyEquiv.contractibleSpace
  have hr := balancedProjection_isNConnected (isQuotientCoveringMap_classifyingSpaceProj G) hE
  let : IsIso (H.map p) := hp.isIso_singularHomologyMap (ModuleCat.of R R) j
  let : IsIso (H.map r) := hr.isIso_singularHomologyMap R (by omega)
  exact (asIso (H.map p)).symm ≪≫
    balancedProductSwap.toHomotopyEquiv.singularHomologyIso (ModuleCat.of R R) j ≪≫
    asIso (H.map r) ≪≫ classifyingSpaceSingularHomologyIsoGroupHomology R G j

/-- Through degree two the homology of the simplex rotation quotient agrees with the group
homology of the opposite binary simplex group, the right deck group of the Spin cover. -/
def rotationQuotientLowHomologyIsoBinaryGroup (R : Type) [CommRing R] (n j : ℕ) (hn : 2 ≤ n)
    (hj : j ≤ 2) :
    ((singularChains R).obj (TopCat.of (SimplexRotationQuotient n))).homology j ≅
      groupHomology (Rep.trivial R (SpinSimplexGroup n).op R) j := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  exact quotientHomologyIsoGroupHomology (spinSimplexQuotientCovering n) R
    (isTwoConnected_rotationSpin n hn) hj

/-- The second integral homology of the simplex rotation quotient is a finite abelian group. -/
theorem finite_rotationQuotientSecondHomology (n : ℕ) (hn : 2 ≤ n) :
    Finite (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup n)
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let C := groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)
  let : Module.Finite ℤ ((C.sc 2).X₂) := by
    change Module.Finite ℤ ((Fin 2 → G) →₀ ℤ)
    infer_instance
  let : Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) 2) := (C.sc 2).finite_homology
  let H := ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2
  let e := (rotationQuotientLowHomologyIsoBinaryGroup ℤ n 2 hn le_rfl).toLinearEquiv
  have hM : H.isModule = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  have hFg : @Module.Finite ℤ H _ _ (AddCommGroup.toIntModule H) :=
    hM ▸ (Module.Finite.equiv e.symm : @Module.Finite ℤ H _ _ H.isModule)
  let : AddGroup.FG H := Module.Finite.iff_addGroup_fg.mp hFg
  refine AddCommGroup.finite_of_fg_isAddTorsion H fun x => ?_
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(n + 2).factorial, Nat.factorial_pos _, ?_⟩
  exact congrArg (fun f : H ⟶ H => f x)
    (factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero n hn)

/-- The order of the binary simplex deck group is the factorial of the vertex count. -/
theorem card_binarySimplexGroup (n : ℕ) [NeZero (n + 1)] :
    Nat.card (SpinSimplexGroup n).op = (n + 2).factorial := by
  let f := spinSimplexProjection n
  let D := (realCliffordSpinDoubleCoverZero (n + 1)).rightHom
  have hker (x : realCliffordSpinGroupZero (n + 1)) : D x = 1 ↔ spinProjection n x = 1 := by
    let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (n + 1)
    rw [show D x = e (spinProjection n x) from
      (realCliffordSpinDoubleCoverZero_rightHom (n + 1) ▸
        spinProjection_toSpecialOrthogonal n x).symm, ← e.map_one]
    change e (spinProjection n x) = e 1 ↔ _
    exact ⟨fun h => e.injective h, congrArg e⟩
  let eker : f.ker ≃ (D ⁻¹' {1}) :=
    { toFun := fun x => ⟨x.val.val, (hker x.val.val).mpr (congrArg Subtype.val x.property)⟩
      invFun := fun x => by
        have hx := (hker x.val).mp x.property
        have hx' : spinProjection n x.val ∈ simplexRotationGroup n :=
          hx.symm ▸ Subgroup.one_mem _
        exact ⟨⟨x.val, hx'⟩, Subtype.ext hx⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hcard : Nat.card f.ker = 2 :=
    (Nat.card_congr eker).trans (card_fiber_realCliffordSpinDoubleCoverZero_rightHom _ 1)
  let a := alternatingRotation n
  let e : alternatingGroup (Vertices n) ≃ simplexRotationGroup n :=
    Equiv.ofBijective a.rangeRestrict
      ⟨fun _ _ h => alternatingRotation_injective n (congrArg Subtype.val h),
        a.rangeRestrict_surjective⟩
  rw [Nat.card_congr (SpinSimplexGroup n).equivOp.symm,
    ← Subgroup.card_ker_mul_card_of_surjective (spinSimplexProjection_surjective n),
    hcard, Nat.card_congr e.symm, two_mul_nat_card_alternatingGroup, Nat.card_perm]
  simp [Vertices]

/-- The index of a subgroup of the binary simplex group with vanishing second integral group
homology annihilates the second integral homology of the rotation quotient. -/
theorem index_nsmul_id_rotationQuotientSecondHomology_eq_zero
    (n : ℕ) [NeZero (n + 1)] (hn : 2 ≤ n) (S : Subgroup (SpinSimplexGroup n).op)
    (hS : Subsingleton (groupHomology (Rep.trivial ℤ S ℤ) 2)) :
    S.index • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 := by
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup n)
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  have hM : Rep.res S.subtype (Rep.trivial ℤ G ℤ) = Rep.trivial ℤ S ℤ := by
    simp only [Rep.res, Rep.trivial, Representation.trivial, MonoidHom.one_comp]
  have h : Subsingleton (groupHomology (Rep.res S.subtype (Rep.trivial ℤ G ℤ)) 2) := hM.symm ▸ hS
  let e := (rotationQuotientLowHomologyIsoBinaryGroup ℤ n 2 hn le_rfl).toLinearEquiv
  ext x
  change S.index • x = 0
  apply e.injective
  rw [map_nsmul, map_zero]
  exact TauCeti.groupHomology.index_nsmul_eq_zero_of_transfer_eq_zero (h.allEq _ _)

/-- The index of every prime-order cyclic subgroup of the binary simplex group annihilates
the rotation quotient's second integral homology. Cauchy's theorem supplies such a subgroup
for each prime dividing the group's order. -/
theorem div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero
    (n p : ℕ) (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ (n + 2).factorial) :
    ((n + 2).factorial / p) •
      𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2) = 0 := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
  let G := (SpinSimplexGroup n).op
  let : Finite (SpinSimplexGroup n) := Set.finite_coe_iff.mpr (finite_spinSimplexGroup n)
  let : Finite G := Finite.of_equiv _ (SpinSimplexGroup n).equivOp
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p
    (by rwa [card_binarySimplexGroup])
  let S := Subgroup.zpowers g
  have hS : S.index * p = (n + 2).factorial := by
    rw [← hg, ← Nat.card_zpowers g, Subgroup.index_mul_card, card_binarySimplexGroup]
  have hi : S.index = (n + 2).factorial / p := by
    rw [← hS, Nat.mul_div_cancel _ hp.pos]
  rw [← hi]
  exact index_nsmul_id_rotationQuotientSecondHomology_eq_zero n hn S
    (Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even (G := S) 2 (by decide))

/-- The gcd of two natural numbers annihilating a module also annihilates it. -/
theorem gcd_nsmul_id_eq_zero {M : ModuleCat ℤ} {d e : ℕ}
    (hd : d • 𝟙 M = 0) (he : e • 𝟙 M = 0) : d.gcd e • 𝟙 M = 0 := by
  rw [← natCast_zsmul (𝟙 M) (d.gcd e), Nat.gcd_eq_gcd_ab, add_zsmul,
    mul_comm (d : ℤ), mul_comm (e : ℤ), mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul,
    hd, he, smul_zero, smul_zero, add_zero]

/-- Multiplication by 24 annihilates the second integral homology of the four-sphere
simplex rotation quotient. -/
theorem nsmul24_id_rotationQuotientFourSecondHomology_eq_zero :
    (24 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 4))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero
    (gcd_nsmul_id_eq_zero
      (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 4 2
        (by decide) (by decide) (by decide))
      (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 4 3
        (by decide) (by decide) (by decide)))
    (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 4 5
      (by decide) (by decide) (by decide))

/-- Multiplication by 24 annihilates the second integral homology of the five-sphere
simplex rotation quotient. -/
theorem nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero :
    (24 : ℕ) • 𝟙 (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 5))).homology 2) = 0 :=
  gcd_nsmul_id_eq_zero
    (gcd_nsmul_id_eq_zero
      (gcd_nsmul_id_eq_zero
        (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 5 2
          (by decide) (by decide) (by decide))
        (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 5 3
          (by decide) (by decide) (by decide)))
      (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 5 5
        (by decide) (by decide) (by decide)))
    (div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero 5 7
      (by decide) (by decide) (by decide))

end TopComb.CriticalSphere
