module

public import TopComb.Homology.ConeOnSubspace
public import TopComb.Homotopy.Backport.UnreducedSuspension
import TauCeti.AlgebraicTopology.Singular.Contractible

@[expose] public section

/-!
# Reduced homology of the suspension

For every space `X` and every `n ≥ 0` there is an isomorphism `H̃ₙ₊₁(SX) ≅ H̃ₙ(X)`, where `SX` is
the unreduced suspension `TauCeti.UnreducedSuspension X`.

* `TopComb.mappingConeCongr`: homeomorphic maps have homeomorphic mapping cones.
* `TopComb.suspensionHomeomorph`: for nonempty `X`, the suspension is the union of two cones over
  `X`, that is the mapping cone of the inclusion of `X` as the base of the cone `CX`.
* `TopComb.reducedHomologyDoubleConeIso`: `H̃ₙ₊₁(CX ∪ CX) ≅ H̃ₙ(X)`. This double cone is defined for
  every `X`; for empty `X` it consists of two points, so it is the join `X * S⁰` in all cases.
* `TopComb.nonempty_reducedHomologySuspensionIso`: `H̃ₙ₊₁(SX) ≅ H̃ₙ(X)`.

The isomorphism is the composite of `H̃ₙ₊₁(CX ∪ CX) ≅ Hₙ₊₁(CX, X)`, which holds since the second
cone is attached along `X` (`TopComb.reducedHomologyConeIso`), and of the connecting morphism
`Hₙ₊₁(CX, X) ⟶ H̃ₙ(X)`, which is an isomorphism since `CX` is contractible.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti
open scoped ContinuousMap unitInterval

universe w v u u₁ u₂ u₃ u₄

namespace TopComb

/-! ### Mapping cones of homeomorphic maps -/

section Congr

variable {X : Type u₁} {Y : Type u₂} {X' : Type u₃} {Y' : Type u₄} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- A commutative square whose vertical maps are homeomorphisms induces a homeomorphism of mapping
cones. -/
def mappingConeCongr (f : C(X, Y)) (f' : C(X', Y')) (h : X ≃ₜ X') (g : Y ≃ₜ Y')
    (hc : ∀ x, g (f x) = f' (h x)) : MappingCone f ≃ₜ MappingCone f' where
  toFun := MappingCone.map f f' h g (ContinuousMap.ext hc)
  invFun := MappingCone.map f' f h.symm g.symm (ContinuousMap.ext fun x => by
    refine g.injective ?_
    simp [hc])
  left_inv z := by
    induction z using MappingCone.ind with
    | hapex => simp
    | hcyl p => simp
    | hbase y => simp
  right_inv z := by
    induction z using MappingCone.ind with
    | hapex => simp
    | hcyl p => simp
    | hbase y => simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Congr

/-! ### The suspension as a union of two cones -/

section DoubleCone

variable (X : Type u₁) [TopologicalSpace X]

/-- The union of two cones over `X` along `X`: the mapping cone of the inclusion of `X` as the base
of the cone over `X`. If `X` is empty, it consists of the two apices. -/
abbrev DoubleCone : Type u₁ := MappingCone (TopologicalCone.inclBase X)

private def lowerPar (t : I) : I := projIcc 0 1 zero_le_one (2 * (t : ℝ))

private def upperPar (t : I) : I := projIcc 0 1 zero_le_one (2 - 2 * (t : ℝ))

private def halfPar (t : I) : I := ⟨(t : ℝ) / 2, by have := t.2.1; positivity, by linarith [t.2.2]⟩

private def coHalfPar (t : I) : I :=
  ⟨1 - (t : ℝ) / 2, by linarith [t.2.2], by linarith [t.2.1]⟩

@[fun_prop]
private theorem continuous_lowerPar : Continuous lowerPar := by unfold lowerPar; fun_prop

@[fun_prop]
private theorem continuous_upperPar : Continuous upperPar := by unfold upperPar; fun_prop

@[fun_prop]
private theorem continuous_halfPar : Continuous halfPar := by unfold halfPar; fun_prop

@[fun_prop]
private theorem continuous_coHalfPar : Continuous coHalfPar := by unfold coHalfPar; fun_prop

private theorem coe_lowerPar {t : I} (h : (t : ℝ) ≤ 1 / 2) : (lowerPar t : ℝ) = 2 * t := by
  rw [lowerPar, projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]

private theorem coe_upperPar {t : I} (h : 1 / 2 ≤ (t : ℝ)) : (upperPar t : ℝ) = 2 - 2 * t := by
  rw [upperPar, projIcc_of_mem zero_le_one ⟨by linarith [t.2.2], by linarith⟩]

private def toDoubleConeFun (p : X × I) : DoubleCone X :=
  if (p.2 : ℝ) ≤ 1 / 2 then MappingCone.mkBase _ (TopologicalCone.mkCone X (lowerPar p.2, p.1))
  else MappingCone.mkCyl _ (upperPar p.2, p.1)

private theorem toDoubleConeFun_of_le {p : X × I} (h : (p.2 : ℝ) ≤ 1 / 2) :
    toDoubleConeFun X p = MappingCone.mkBase _ (TopologicalCone.mkCone X (lowerPar p.2, p.1)) :=
  ite_eq_left h

private theorem toDoubleConeFun_of_ge {p : X × I} (h : 1 / 2 ≤ (p.2 : ℝ)) :
    toDoubleConeFun X p = MappingCone.mkCyl _ (upperPar p.2, p.1) := by
  obtain h | h := h.lt_or_eq
  · exact ite_eq_right h.not_ge
  · rw [toDoubleConeFun_of_le X h.ge]
    have h₁ : lowerPar p.2 = 1 := Subtype.ext (by rw [coe_lowerPar h.ge, ← h]; norm_num)
    have h₂ : upperPar p.2 = 1 := Subtype.ext (by rw [coe_upperPar h.le, ← h]; norm_num)
    rw [h₁, h₂, TopologicalCone.mkCone_one, MappingCone.mkCyl_one]

private theorem continuous_toDoubleConeFun : Continuous (toDoubleConeFun X) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun p hp => ?_
  rw [← toDoubleConeFun_of_le X hp.le, toDoubleConeFun_of_ge X hp.ge]

private def toDoubleCone : C(UnreducedSuspension X, DoubleCone X) :=
  UnreducedSuspension.lift ⟨toDoubleConeFun X, continuous_toDoubleConeFun X⟩
    (fun x x' => by
      have h : lowerPar 0 = 0 := Subtype.ext (by rw [coe_lowerPar (by simp)]; simp)
      change toDoubleConeFun X (x, 0) = toDoubleConeFun X (x', 0)
      rw [toDoubleConeFun_of_le X (by simp), toDoubleConeFun_of_le X (by simp), h,
        TopologicalCone.mkCone_zero, TopologicalCone.mkCone_zero])
    (fun x x' => by
      have h : upperPar 1 = 0 := Subtype.ext (by rw [coe_upperPar (by norm_num)]; simp)
      change toDoubleConeFun X (x, 1) = toDoubleConeFun X (x', 1)
      rw [toDoubleConeFun_of_ge X (by norm_num), toDoubleConeFun_of_ge X (by norm_num), h,
        MappingCone.mkCyl_zero, MappingCone.mkCyl_zero])

private theorem toDoubleCone_mk (p : X × I) :
    toDoubleCone X (UnreducedSuspension.mk X p) = toDoubleConeFun X p :=
  UnreducedSuspension.lift_mk _ _ _ p

private theorem halfPar_zero : halfPar 0 = 0 := Subtype.ext (by simp [halfPar])

private theorem coHalfPar_zero : coHalfPar 0 = 1 := Subtype.ext (by simp [coHalfPar])

private theorem halfPar_one : halfPar 1 = coHalfPar 1 :=
  Subtype.ext (by simp only [halfPar, coHalfPar, Icc.coe_one]; norm_num)

variable [Nonempty X]

private def fromLowerCone : C(TopologicalCone X, UnreducedSuspension X) :=
  MappingCone.lift (UnreducedSuspension.mk X (Classical.arbitrary X, 0))
    ⟨fun p => UnreducedSuspension.mk X (p.2, halfPar p.1), by fun_prop⟩
    ⟨fun x => UnreducedSuspension.mk X (x, halfPar 1), by fun_prop⟩
    (fun x => by
      change UnreducedSuspension.mk X (x, halfPar 0) = _
      rw [halfPar_zero]
      exact UnreducedSuspension.mk_zero_eq _ _)
    (fun x => rfl)

private theorem fromLowerCone_mkCone (p : I × X) :
    fromLowerCone X (TopologicalCone.mkCone X p) = UnreducedSuspension.mk X (p.2, halfPar p.1) := by
  rw [TopologicalCone.mkCone_def]
  exact MappingCone.lift_mkCyl _ _ p

private theorem fromLowerCone_inclBase (x : X) :
    fromLowerCone X (TopologicalCone.inclBase X x) = UnreducedSuspension.mk X (x, halfPar 1) := by
  rw [TopologicalCone.inclBase_def]
  exact MappingCone.lift_mkBase _ _ x

private def fromDoubleCone : C(DoubleCone X, UnreducedSuspension X) :=
  MappingCone.lift (UnreducedSuspension.mk X (Classical.arbitrary X, 1))
    ⟨fun p => UnreducedSuspension.mk X (p.2, coHalfPar p.1), by fun_prop⟩ (fromLowerCone X)
    (fun x => by
      change UnreducedSuspension.mk X (x, coHalfPar 0) = _
      rw [coHalfPar_zero]
      exact UnreducedSuspension.mk_one_eq _ _)
    (fun x => by
      rw [fromLowerCone_inclBase, halfPar_one]
      rfl)

private theorem fromDoubleCone_mkCyl (p : I × X) :
    fromDoubleCone X (MappingCone.mkCyl _ p) = UnreducedSuspension.mk X (p.2, coHalfPar p.1) :=
  MappingCone.lift_mkCyl _ _ p

private theorem fromDoubleCone_mkBase (z : TopologicalCone X) :
    fromDoubleCone X (MappingCone.mkBase _ z) = fromLowerCone X z :=
  MappingCone.lift_mkBase _ _ z

private theorem from_to (z : UnreducedSuspension X) : fromDoubleCone X (toDoubleCone X z) = z := by
  induction z using UnreducedSuspension.induction with | h p => ?_
  obtain ⟨x, t⟩ := p
  rw [toDoubleCone_mk]
  obtain h | h := le_total (t : ℝ) (1 / 2)
  · rw [toDoubleConeFun_of_le X h, fromDoubleCone_mkBase, fromLowerCone_mkCone]
    refine congrArg (fun t => UnreducedSuspension.mk X (x, t)) (Subtype.ext ?_)
    simp only [halfPar, coe_lowerPar h]
    ring
  · rw [toDoubleConeFun_of_ge X h, fromDoubleCone_mkCyl]
    refine congrArg (fun t => UnreducedSuspension.mk X (x, t)) (Subtype.ext ?_)
    simp only [coHalfPar, coe_upperPar h]
    ring

omit [Nonempty X] in
private theorem to_lower (p : I × X) :
    toDoubleCone X (UnreducedSuspension.mk X (p.2, halfPar p.1)) =
      MappingCone.mkBase _ (TopologicalCone.mkCone X p) := by
  have h : (halfPar p.1 : ℝ) ≤ 1 / 2 := by
    simp only [halfPar]
    linarith [p.1.2.2]
  rw [toDoubleCone_mk, toDoubleConeFun_of_le X h]
  refine congrArg (fun t => MappingCone.mkBase _ (TopologicalCone.mkCone X (t, p.2)))
    (Subtype.ext ?_)
  rw [coe_lowerPar h]
  simp only [halfPar]
  ring

omit [Nonempty X] in
private theorem to_upper (p : I × X) :
    toDoubleCone X (UnreducedSuspension.mk X (p.2, coHalfPar p.1)) = MappingCone.mkCyl _ p := by
  have h : 1 / 2 ≤ (coHalfPar p.1 : ℝ) := by
    simp only [coHalfPar]
    linarith [p.1.2.2]
  rw [toDoubleCone_mk, toDoubleConeFun_of_ge X h]
  refine congrArg (fun t => MappingCone.mkCyl _ (t, p.2)) (Subtype.ext ?_)
  rw [coe_upperPar h]
  simp only [coHalfPar]
  ring

private theorem to_from (z : DoubleCone X) : toDoubleCone X (fromDoubleCone X z) = z := by
  induction z using MappingCone.ind with
  | hapex =>
    rw [← MappingCone.mkCyl_zero (Classical.arbitrary X), fromDoubleCone_mkCyl, to_upper]
  | hcyl p => rw [fromDoubleCone_mkCyl, to_upper]
  | hbase z =>
    rw [fromDoubleCone_mkBase]
    induction z using MappingCone.ind with
    | hapex =>
      have h : MappingCone.apex (ContinuousMap.id X) =
          TopologicalCone.mkCone X (0, Classical.arbitrary X) :=
        (TopologicalCone.apex_def X).symm.trans (TopologicalCone.mkCone_zero _).symm
      rw [h, fromLowerCone_mkCone, to_lower]
    | hcyl p =>
      have h : MappingCone.mkCyl (ContinuousMap.id X) p = TopologicalCone.mkCone X p :=
        (DFunLike.congr_fun (TopologicalCone.mkCone_def X) p).symm
      rw [h, fromLowerCone_mkCone, to_lower]
    | hbase x =>
      have h : MappingCone.mkBase (ContinuousMap.id X) x = TopologicalCone.mkCone X (1, x) :=
        (DFunLike.congr_fun (TopologicalCone.inclBase_def X) x).symm.trans
          (TopologicalCone.mkCone_one x).symm
      rw [h, fromLowerCone_mkCone, to_lower]

/-- For a nonempty space `X`, the unreduced suspension is the union of two cones over `X`. -/
@[no_expose] def suspensionHomeomorph : UnreducedSuspension X ≃ₜ DoubleCone X where
  toFun := toDoubleCone X
  invFun := fromDoubleCone X
  left_inv := from_to X
  right_inv := to_from X
  continuous_toFun := (toDoubleCone X).continuous
  continuous_invFun := (fromDoubleCone X).continuous

end DoubleCone

/-! ### Reduced homology -/

section Homology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (X : Type w) [TopologicalSpace X]

private def baseHomeomorph : X ≃ₜ (range (TopologicalCone.inclBase X) : Set (TopologicalCone X)) :=
  TopologicalCone.isClosedEmbedding_inclBase.isEmbedding.toHomeomorph

/-- **Homology of the union of two cones.** For every space `X` and every `n`,
`H̃ₙ₊₁(CX ∪ CX) ≅ H̃ₙ(X)`. -/
@[no_expose] def reducedHomologyDoubleConeIso (n : ℕ) :
    (reducedSingularHomologyFunctor R (n + 1)).obj (TopCat.of (DoubleCone X)) ≅
      (reducedSingularHomologyFunctor R n).obj (TopCat.of X) :=
  (mappingConeCongr (TopologicalCone.inclBase X) (ContinuousMap.subtypeVal _) (baseHomeomorph X)
      (Homeomorph.refl _) fun _ => rfl).toHomotopyEquiv.reducedSingularHomologyIso R (n + 1) ≪≫
    reducedHomologyConeIso (range (TopologicalCone.inclBase X)) R
      TopologicalCone.isClosedEmbedding_inclBase.isClosed_range (n + 1) ≪≫
    (@asIso _ _ _ _ ((TopPair.ofSubset (X := TopCat.of (TopologicalCone X))
      (range (TopologicalCone.inclBase X))).reducedSingularHomologyδ R n)
      (TopPair.isIso_reducedSingularHomologyδ _ R
        (isZero_reducedSingularHomology_topologicalCone R X (n + 1))
        (isZero_reducedSingularHomology_topologicalCone R X n))) ≪≫
    (baseHomeomorph X).symm.toHomotopyEquiv.reducedSingularHomologyIso R n

/-- **Homology of the suspension.** For every space `X` and every `n`, there is an isomorphism
`H̃ₙ₊₁(SX) ≅ H̃ₙ(X)`. -/
theorem nonempty_reducedHomologySuspensionIso (n : ℕ) :
    Nonempty ((reducedSingularHomologyFunctor R (n + 1)).obj (TopCat.of (UnreducedSuspension X)) ≅
      (reducedSingularHomologyFunctor R n).obj (TopCat.of X)) := by
  obtain hX | hX := isEmpty_or_nonempty X
  · have : IsEmpty (UnreducedSuspension X) :=
      ⟨fun z => by induction z using UnreducedSuspension.induction with | h p => exact hX.elim p.1⟩
    exact ⟨(isZero_reducedSingularHomologyFunctor_of_isEmpty R _ _).iso
      (isZero_reducedSingularHomologyFunctor_of_isEmpty R _ _)⟩
  · exact ⟨(suspensionHomeomorph X).toHomotopyEquiv.reducedSingularHomologyIso R (n + 1) ≪≫
      reducedHomologyDoubleConeIso R X n⟩

end Homology

end TopComb
