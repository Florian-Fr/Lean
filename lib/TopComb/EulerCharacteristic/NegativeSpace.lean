module

public import TopComb.EulerCharacteristic.ProductInvariant

@[expose] public section

/-!
# Products with a space of Euler characteristic `-1`

* `eulerChar_prod_negComplex`: `χ(Q × A) = -χ(Q)` for a compact Euclidean neighborhood retract `Q`
  and the wedge `A` of two circles.
* `fixedOrbitEulerChar_prod_of_trivial`: `(X × A)^K/NK = X^K/NK × A` for a space `A` with trivial
  action, on the level of Euler characteristics.
-/

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

open Cech

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

/-- The one-element group is a compact Lie group of dimension `0`. -/
theorem isFiniteDimRealLieGroup_punit :
    TopologicalGroup.IsFiniteDimRealLieGroup PUnit.{u + 1} := by
  have h := isFiniteDimRealLieGroup_subgroup_of_isClosed
    (isFiniteDimRealLieGroup_of_isClosed (n := 0)
      (K := (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 0) ℝ))) isClosed_univ) ⊥ (by
        have := (isFiniteDimRealLieGroup_of_isClosed (n := 0)
          (K := (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 0) ℝ))) isClosed_univ).t2Space
        simp)
  exact h.of_continuousMulEquiv
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- The spaces `W^K/NK` of an action of the one-element group are `W`. -/
def fixedOrbitSpacePUnitHomeomorph (K : Subgroup PUnit.{u + 1}) (W : Type u) [TopologicalSpace W]
    [MulAction PUnit.{u + 1} W] : FixedOrbitSpace K W ≃ₜ W where
  toFun := Quotient.lift (fun w => (w : W)) (by
    rintro _ w ⟨n, rfl⟩
    exact one_smul PUnit.{u + 1} (w : W))
  invFun w := Quotient.mk _ ⟨w, fun k _ => one_smul PUnit.{u + 1} w⟩
  left_inv q := by
    induction q using Quotient.inductionOn with | h w => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_id.subtype_mk _)

/-- **Products with the wedge `A` of two circles**: `χ(Q × A) = -χ(Q)` for a compact Euclidean
neighborhood retract `Q`. -/
theorem eulerChar_prod_negComplex {Q : Type u} [TopologicalSpace Q] [CompactSpace Q]
    (h : IsENR Q) : eulerChar (Q × negComplex.{u}.space) ∅ = -eulerChar Q ∅ := by
  let _ : MulAction PUnit.{u + 1} Q :=
    { smul := fun _ q => q, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hQ : IsGENR PUnit.{u + 1} Q := isGENR_of_trivial isFiniteDimRealLieGroup_punit h
    fun _ _ => rfl
  have key := apply_negComplex (productEulerInvariant isFiniteDimRealLieGroup_punit hQ
    (K := ⊤) isClosed_univ)
  rw [productEulerInvariant_apply, productEulerInvariant_apply, fixedOrbitEulerChar,
    fixedOrbitEulerChar, eulerChar_eq_of_homeomorph (fixedOrbitSpacePUnitHomeomorph _ _)
      (B := ∅) preimage_empty, eulerChar_eq_of_homeomorph (fixedOrbitSpacePUnitHomeomorph _ _)
      (B := ∅) preimage_empty] at key
  rw [key]
  have : Unique (FiniteGComplex.orbit (⊤ : Subgroup PUnit.{u + 1}) isClosed_univ).space :=
    { default := ((1 : PUnit.{u + 1}) : PUnit.{u + 1} ⧸ (⊤ : Subgroup PUnit.{u + 1}))
      uniq := fun _ => (QuotientGroup.subsingleton_quotient_top (G := PUnit.{u + 1})).elim _ _ }
  exact congrArg Neg.neg (eulerChar_eq_of_homeomorph (Homeomorph.prodUnique Q _)
    (B := ∅) preimage_empty)

/-- The wedge of two circles is a compact Euclidean neighborhood retract. -/
theorem isENR_negComplex : IsENR negComplex.{u}.space ∧ CompactSpace negComplex.{u}.space := by
  have := negComplex.{u}.finite
  exact ⟨(negComplex.{u}.isGENR isFiniteDimRealLieGroup_punit).isENR,
    (negComplex.{u}.complex.compactSpace_metrizableSpace_of_finite
      isFiniteDimRealLieGroup_punit).1⟩

variable {G : Type u} [Group G] {X A : Type u} [TopologicalSpace X] [TopologicalSpace A]
  [MulAction G X] [MulAction G A]

/-- `(X × A)^K/NK ≃ₜ X^K/NK × A` for a space `A` with trivial action. -/
def fixedOrbitSpaceProdHomeomorph [ContinuousConstSMul G X] (K : Subgroup G)
    (htriv : ∀ (g : G) (a : A), g • a = a) :
    FixedOrbitSpace K (X × A) ≃ₜ FixedOrbitSpace K X × A :=
  let e : fixedSubMulAction K (X × A) ≃ₜ fixedSubMulAction K X × A :=
    { toFun := fun p => (⟨p.1.1, fun k hk => congrArg Prod.fst (p.2 k hk)⟩, p.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), fun k hk => Prod.ext (p.1.2 k hk) (htriv k p.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let _ : MulAction (Subgroup.normalizer (K : Set G)) A := inferInstance
  (orbitQuotientCongr e fun _ _ => rfl).trans
    (orbitProdHomeomorphOfTrivial fun n a => htriv n a)

/-- **The additive inverse** (tom Dieck, Chapter IV, p. 230): `χ((X × A)^K/NK) = -χ(X^K/NK)` for
the wedge `A` of two circles with trivial action. -/
theorem fixedOrbitEulerChar_prod_negComplex [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X) [CompactSpace X]
    [MulAction G negComplex.{u}.space]
    (htriv : ∀ (g : G) (a : negComplex.{u}.space), g • a = a) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K (X × negComplex.{u}.space) = -fixedOrbitEulerChar K X := by
  have := h.continuousSMul
  obtain ⟨h₁, _⟩ := h.isENR_fixedOrbitSpace hG hK
  exact (eulerChar_eq_of_homeomorph (fixedOrbitSpaceProdHomeomorph K htriv)
    (B := ∅) preimage_empty).trans (eulerChar_prod_negComplex h₁)

end TopComb
