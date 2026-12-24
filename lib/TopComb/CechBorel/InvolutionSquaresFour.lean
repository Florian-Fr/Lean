module

public import TopComb.CechBorel.ProjectiveFourReduction
public import TopComb.CechBorel.ProjectiveReduction
public import TopComb.CechBorel.SquaresCech

/-!
# `Sq¹` vanishes on the classes that lift to the coefficients `ℤ₄`

* `Cech.fourReduceHom`: the reduction `Ȟⁿ(X, A; ℤ₄) → Ȟⁿ(X, A; ℤ₂)` of the coefficients;
* `Cech.sq_one_fourReduceHom`: `Sq¹ : Ȟⁿ(X, A; ℤ₂) → Ȟⁿ⁺¹(X, A; ℤ₂)` is zero on its image, for every
  pair `(X, A)` and `n ≥ 1`.

For a cocycle `c` with values in `ℤ₄` and its reduction `a`, write `c = s ∘ a + 2 v` with the
section `s : ℤ₂ → ℤ₄` with the values `0`, `1`. The coboundary of `s ∘ a` is `2 (a ∪ₙ₋₁ a)`, so
`a ∪ₙ₋₁ a = δv`; the cochain `v` vanishes on the simplices over `A`, because `c` and `a` do.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Steenrod

universe u

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction TopComb.Cech.GCovering.instMulActionVertex
  ModuleCat.instLinear

namespace TopComb.CechBorel

section Tuples

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid instSMulWithZeroInt AddGroup.intSMulWithZero

variable {W : Type u} [MulAction PUnit.{1} W] {K L : PreAbstractSimplicialComplex W}

/-- The difference of a cocycle with values in `ℤ₄` and the lift with the values `0`, `1` of its
reduction is twice a cochain with values in `ℤ₂`. -/
def halfCochain {n : ℕ} (z : cochains K L (trivialCoeff PUnit.{1} fourCoeff.{u}) n)
    (c : cochains K L (twoCoeff.{u} PUnit.{1}) n) : cochains K L (twoCoeff.{u} PUnit.{1}) n :=
  ⟨fun w => ULift.up (fourHalf ((z.1 w : ULift.{u} (ZMod 4)).down - twoSection (c.1 w).down)),
    fun g x y h => by
      have h1 : z.1 y = z.1 x := cochains_smul z g h
      have h2 : c.1 y = c.1 x := cochains_smul c g h
      change ULift.up (fourHalf ((z.1 y : ULift.{u} (ZMod 4)).down - twoSection (c.1 y).down)) = _
      rw [h1, h2]
      rfl,
    fun x h => by
      have h1 : z.1 x = 0 := z.2.2 x h
      have h2 : c.1 x = 0 := c.2.2 x h
      change ULift.up (fourHalf ((z.1 x : ULift.{u} (ZMod 4)).down - twoSection (c.1 x).down)) = 0
      rw [h1, h2]
      rfl⟩

/-- **`Sq¹` of the reduction of a cocycle** with values in `ℤ₄` is zero. -/
theorem sqClass_one_eq_zero_of_four {m : ℕ}
    (z : cocycles K L (trivialCoeff PUnit.{1} fourCoeff.{u}) (m + 1))
    (c : cocycles K L (twoCoeff.{u} PUnit.{1}) (m + 1))
    (hcz : ∀ w, fourReduction (z.1.1 w : ULift.{u} (ZMod 4)).down = (c.1.1 w).down) :
    sqClass 1 (m + 2) c = 0 := by
  rw [sqClass, ite_eq_left (Nat.le_add_left 1 m)]
  refine (cocycleClass_succ_eq_zero_iff _).2 ⟨halfCochain z.1 c.1, Subtype.ext (funext fun w =>
    ULift.ext (twoInclusion_injective ?_))⟩
  have h1 := alternating_sum_twoSection m (a := (famCocycle c).1) (famCocycle_degree c)
    (famCocycle c).2.2 w
  have h2 : ∀ w, (famCocycle c).1 (m + 1) w = (c.1.1 w).down := fun w =>
    congrFun (fam_self c.1) w
  have h3 : ∑ j : Fin (m + 3), (-1) ^ (j : ℕ) *
      (z.1.1 (w.comp j.succAbove) : ULift.{u} (ZMod 4)).down = 0 :=
    (down_coboundary_four z.1 w).symm.trans (congrArg (fun x : ULift.{u} (ZMod 4) => x.down)
      (congrFun (congrArg Subtype.val (mem_cocycles.1 z.2)) w))
  have h4 : ∀ w, twoInclusion ((halfCochain z.1 c.1).1 w).down =
      (z.1.1 w : ULift.{u} (ZMod 4)).down - twoSection (c.1.1 w).down := fun w =>
    twoInclusion_fourHalf _ (by rw [map_sub, fourReduction_twoSection, hcz, sub_self])
  refine (congrArg twoInclusion (down_coboundary_two (halfCochain z.1 c.1) w)).trans ?_
  refine Eq.trans ?_ h1
  rw [map_sum]
  have h6 : ∀ j : Fin (m + 3), twoInclusion ((halfCochain z.1 c.1).1 (w.comp j.succAbove)).down =
      (-1) ^ (j : ℕ) * (z.1.1 (w.comp j.succAbove) : ULift.{u} (ZMod 4)).down -
        (-1) ^ (j : ℕ) * twoSection ((famCocycle c).1 (m + 1) (w.comp j.succAbove)) := fun j => by
    refine Eq.trans ?_ (congrArg (fun r => (-1) ^ (j : ℕ) * (z.1.1 (w.comp j.succAbove) :
      ULift.{u} (ZMod 4)).down - (-1) ^ (j : ℕ) * twoSection r) (h2 (w.comp j.succAbove)).symm)
    rw [← mul_sub, ← h4, neg_one_pow_twoInclusion]
  rw [Finset.sum_congr rfl fun j _ => h6 j, Finset.sum_sub_distrib, h3, zero_sub, h1]
  exact neg_twoInclusion _

end Tuples

/-- A cocycle with values in `ℤ₄` has a reduction. -/
theorem exists_reduction_cocycle {W : Type u} [MulAction PUnit.{1} W]
    {K L : PreAbstractSimplicialComplex W} {n : ℕ}
    (z : cocycles K L (trivialCoeff PUnit.{1} fourCoeff.{u}) n) :
    ∃ c : cocycles K L (twoCoeff.{u} PUnit.{1}) n,
      ∀ w, fourReduction (z.1.1 w : ULift.{u} (ZMod 4)).down = (c.1.1 w).down := by
  let c : cochains K L (twoCoeff.{u} PUnit.{1}) n :=
    ⟨fun w => ULift.up (fourReduction (z.1.1 w : ULift.{u} (ZMod 4)).down),
      fun g x y h => by
        have h1 : z.1.1 y = z.1.1 x := cochains_smul z.1 g h
        change ULift.up (fourReduction (z.1.1 y : ULift.{u} (ZMod 4)).down) = _
        rw [h1]
        rfl,
      fun x h => by
        have h1 : z.1.1 x = 0 := z.1.2.2 x h
        change ULift.up (fourReduction (z.1.1 x : ULift.{u} (ZMod 4)).down) = 0
        rw [h1]
        rfl⟩
  refine ⟨⟨c, mem_cocycles.2 (Subtype.ext (funext fun w => ULift.ext ?_))⟩, fun _ => rfl⟩
  refine (down_coboundary_two c w).trans ((fourReduction_alternating_sum _).symm.trans ?_)
  rw [← down_coboundary_four z.1 w, mem_cocycles.1 z.2]
  rfl

end TopComb.CechBorel

namespace TopComb.Cech

open TopComb.CechBorel

variable {X : Type u} [TopologicalSpace X] (A : Set X)

/-- **The reduction of the coefficients** `Ȟⁿ(X, A; ℤ₄) → Ȟⁿ(X, A; ℤ₂)`. -/
def fourReduceHom (n : ℕ) : cohomology PUnit.{1} X A fourCoeff.{u} n →+
    cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod 2)) n :=
  ((modCohomologyIso 2 .rel A n).inv.hom ∘ₗ
    (coefficientMap .rel A fourToTwo.{u} n).hom).toAddMonoidHom

variable {A}

/-- **The reduction of the coefficients is computed on cocycles** of the Borel nerves of the trivial
group. -/
theorem fourReduceHom_cocycleClass {n : ℕ} (𝒰 : GCovering PUnit.{1} X)
    (z : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 A)
      (trivialCoeff PUnit.{1} fourCoeff.{u}) n)
    (c : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 A) (twoCoeff.{u} PUnit.{1}) n)
    (hcz : ∀ w, fourReduction (z.1.1 w : ULift.{u} (ZMod 4)).down = (c.1.1 w).down) :
    fourReduceHom A n ((trivialGroupIso A fourCoeff.{u} n).hom.hom
      ((CechBorel.toCohomologyIn Set.univ A _ n 𝒰).hom (cocycleClass _ _ _ n z))) =
        (trivialGroupIso A (fieldCoeff.{0, u} (ZMod 2)) n).hom.hom
          ((CechBorel.toCohomologyIn Set.univ A _ n 𝒰).hom (cocycleClass _ _ _ n c)) := by
  have he := vertexEquiv_borelNerve 𝒰 A
  have e₁ := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_subsingletonIso 𝒰 A
    fourCoeff.{u} n)) (cocycleClass _ _ _ n z)).trans (congrArg (toCohomology .rel A _ n 𝒰).hom
      (orderedTupleIso_hom_cocycleClass he z (d_tupleToOrderedHom_eq_zero he z)))
  have e₂ := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_subsingletonIso 𝒰 A
    (fieldCoeff.{0, u} (ZMod 2)) n)) (cocycleClass _ _ _ n c)).trans
      (congrArg (toCohomology .rel A _ n 𝒰).hom
        (orderedTupleIso_hom_cocycleClass he c (d_tupleToOrderedHom_eq_zero he c)))
  refine (congrArg _ e₁).trans (Eq.trans ?_ e₂.symm)
  set a := (relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) ℤ fourCoeff.{u}).moduleCatCyclesMk
    (tupleToOrderedHom _ _ _ n z.1) (n + 1) (next_nat n) (d_tupleToOrderedHom_eq_zero he z) with ha
  set a' := (relCochainComplex 𝒰.nerve (𝒰.subnerve .rel A) (ZMod 2)
    (fieldCoeff.{0, u} (ZMod 2))).moduleCatCyclesMk
      (tupleToOrderedHom _ _ _ n c.1) (n + 1) (next_nat n)
        (d_tupleToOrderedHom_eq_zero he c) with ha'
  obtain ⟨b, hb, hb'⟩ := nerveModCohomologyIso_homologyπ 𝒰.nerve (𝒰.subnerve .rel A) 2 a'
  have h1 := ConcreteCategory.congr_hom (map_toCohomology_modCohomologyIso_hom 2 .rel A n 𝒰)
    ((relCochainComplex _ _ _ _).homologyπ n a')
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomology_coefficientMap .rel A fourToTwo.{u} n 𝒰))
      ((relCochainComplex _ _ _ _).homologyπ n a)
  have h3 : HomologicalComplex.homologyMap ((relChainComplex 𝒰.nerve (𝒰.subnerve .rel A)
      ℤ).linearYonedaObjMap ℤ fourToTwo.{u}) n ((relCochainComplex _ _ _ _).homologyπ n a) =
      (relCochainComplex _ _ ℤ (modCoeff.{u} 2)).homologyπ n b := by
    refine (HomologicalComplex.moduleCat_homologyMap_homologyπ _ n a).trans (congrArg _ ?_)
    apply HomologicalComplex.moduleCat_iCycles_injective
    refine (ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply _ _ _ _ _).trans (Eq.trans ?_
      hb'.symm)
    refine (congrArg (fun φ : (relChainComplex 𝒰.nerve (𝒰.subnerve .rel A) ℤ).X n ⟶
      fourCoeff.{u} => φ ≫ fourToTwo.{u})
        (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (cochainReductionLinear 2 𝒰.nerve (𝒰.subnerve .rel A) n)
      (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have key : ∀ x : RelChain 𝒰.nerve (𝒰.subnerve .rel A) ℤ n,
        fourToTwo.{u}.hom (cochainHom (tupleToOrderedHom 𝒰.nerve (𝒰.subnerve .rel A)
          (trivialVertexEquiv 𝒰) n z.1) x) = (cochainHom (tupleToOrderedHom 𝒰.nerve
            (𝒰.subnerve .rel A) (trivialVertexEquiv 𝒰) n c.1) (reduction 2 n x) :
              ULift.{u} (ZMod 2)) := fun x => by
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | single d r =>
        have h1 : (Finsupp.single d r : RelChain 𝒰.nerve (𝒰.subnerve .rel A) ℤ n) =
            r • Finsupp.single d 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul, map_zsmul, map_zsmul]
        refine congrArg (r • ·) ?_
        rw [reduction_single, Int.cast_one]
        refine (congrArg fourToTwo.{u}.hom (tupleToOrderedHom_single z.1 d)).trans
          (Eq.trans ?_ (tupleToOrderedHom_single c.1 d).symm)
        by_cases hs : Spans (borelNerve 𝒰 Set.univ)
            ((trivialVertexEquiv 𝒰).symm ∘ d.cell.vertexEmbedding)
        · rw [value_of_spans z.1 hs, value_of_spans c.1 hs]
          refine ULift.ext (Eq.trans ?_ (hcz _))
          exact (by decide : ∀ a : ZMod 4, (a.val : ZMod 2) = fourReduction a) _
        · rw [value, value, dite_eq_right hs, dite_eq_right hs]
          exact map_zero _
    exact key x
  have h4 : (coefficientMap .rel A fourToTwo.{u} n).hom
      ((toCohomology .rel A fourCoeff.{u} n 𝒰).hom ((relCochainComplex _ _ _ _).homologyπ n a))
      = (modCohomologyIso 2 .rel A n).hom ((toCohomology .rel A
        (fieldCoeff.{0, u} (ZMod 2)) n 𝒰).hom ((relCochainComplex _ _ _ _).homologyπ n a')) := by
    refine h2.trans (Eq.trans ?_ h1.symm)
    exact congrArg (fun z => (toCohomology .rel A (modCoeff.{u} 2) n 𝒰).hom z) (h3.trans hb.symm)
  refine (congrArg (fun z => (modCohomologyIso 2 .rel A n).inv z) h4).trans ?_
  exact ConcreteCategory.congr_hom (modCohomologyIso 2 .rel A n).hom_inv_id _

/-- **`Sq¹` is zero on the classes that lift to the coefficients `ℤ₄`.** -/
theorem sq_one_fourReduceHom {m : ℕ} (h : 1 + (m + 1) = m + 2)
    (x : cohomology PUnit.{1} X A fourCoeff.{u} (m + 1)) :
    (sq A 1 (m + 1) (m + 2) h).hom (fourReduceHom A (m + 1) x) = 0 := by
  obtain ⟨y, rfl⟩ := (trivialGroupIso A fourCoeff.{u} (m + 1)).toLinearEquiv.surjective x
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq y
  obtain ⟨z, rfl⟩ := exists_cocycleClass y
  obtain ⟨c, hc⟩ := exists_reduction_cocycle z
  refine (congrArg _ (fourReduceHom_cocycleClass 𝒰 z c hc)).trans ?_
  refine (trivialGroupIso_sq_apply 1 (m + 1) (m + 2) h _).symm.trans ?_
  rw [sq_toCohomologyIn, tupleSq_cocycleClass, sqClass_one_eq_zero_of_four z c hc]
  exact (congrArg _ (map_zero _)).trans (map_zero _)

end TopComb.Cech
