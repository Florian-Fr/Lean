module

public import TopComb.TopologicalPach.SignedIntersectionChain
public import TopComb.TopologicalPach.IntersectionSlice
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-! # Point cochains of a diagonal pairing

Fixing a singular vertex in the second argument of a cocycle on a product gives
a cocycle on the first factor. In particular its class pulls back to zero under
a map annihilating top cohomology. It is not necessary to identify the point
cochain by a separate intersection-number or local-degree calculation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TauCeti TensorProduct SSet
open scoped Simplicial

namespace TopComb.TopologicalPach

variable {R : Type} [CommRing R]

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The cochain obtained by pairing all chains in the first factor with a fixed
zero-chain in the second factor. -/
def fieldRightPointCochain {X Y : TopCat.{0}} {d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    (b : (fieldCoeff R) ⟶ (fieldChains R Y).X 0) : (fieldChains R X).X d ⟶ (fieldCoeff R) :=
  ModuleCat.ofHom (U.hom ∘ₗ ((singularCrossProduct R X Y).f d).hom ∘ₗ
    (ιTensorObj (fieldChains R X) (fieldChains R Y) d 0 d (add_zero d)).hom ∘ₗ
      ((TensorProduct.mk R ((fieldChains R X).X d) ((fieldChains R Y).X 0)).flip (b 1)))

theorem fieldRightPointCochain_eval {X Y : TopCat.{0}} {d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    (a : (fieldCoeff R) ⟶ (fieldChains R X).X d) (b : (fieldCoeff R) ⟶ (fieldChains R Y).X 0) :
    fieldRightPointCochain U b (a 1) = fieldIntersectionEval U a b := by
  unfold fieldRightPointCochain fieldIntersectionEval fieldShufflePair RelativeProduct.tensorChain
  rw [dite_eq_left (add_zero d)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rfl

theorem fieldRightPointCochain_closed {X Y : TopCat.{0}} {d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    (hU : (fieldChains R (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (b : (fieldCoeff R) ⟶ (fieldChains R Y).X 0) :
    (fieldChains R X).d (d+1) d ≫ fieldRightPointCochain U b = 0 := by
  apply SSet.chainComplex_hom_ext
  intro a
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (((TopCat.toSSet.obj X).ιChainComplex (R := (fieldCoeff R)) a ≫
    (fieldChains R X).d (d+1) d) ≫ fieldRightPointCochain U b) 1 = 0
  rw [ModuleCat.comp_apply, fieldRightPointCochain_eval]
  have h := fieldIntersectionEval_boundary (by omega : (d+1)+0=d+1) U hU
    ((TopCat.toSSet.obj X).ιChainComplex a) b
  rw [ChainComplex.next_nat_succ, ChainComplex.next_nat_zero] at h
  rw [h]
  unfold fieldIntersectionEval fieldShufflePair RelativeProduct.tensorChain
  rw [dite_eq_right (by omega : ¬ (d+1)+0=d), zero_comp, zero_comp]
  simp

/-- The singular cochain complex of `X` with coefficients in `R`. -/
abbrev singularFieldCochains (R : Type) [CommRing R] (X : TopCat.{0}) :=
  (fieldChains R X).linearYonedaObj R (fieldCoeff R)

/-- The point cochain as an actual cocycle of the singular cochain complex. -/
def fieldRightPointCycle {X Y : TopCat.{0}} {d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    (hU : (fieldChains R (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (b : (fieldCoeff R) ⟶ (fieldChains R Y).X 0) :
    (singularFieldCochains R X).cycles d :=
  (singularFieldCochains R X).moduleCatCyclesMk (fieldRightPointCochain U b) (d+1) (by simp)
    (by rw [TauCeti.ChainComplex.linearYonedaObj_d_apply]; exact fieldRightPointCochain_closed U hU b)

theorem fieldRightPointCycle_rep {X Y : TopCat.{0}} {d : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X d ⟶ (fieldCoeff R))
    (hU : (fieldChains R (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (b : (fieldCoeff R) ⟶ (fieldChains R Y).X 0) :
    (singularFieldCochains R X).iCycles d (fieldRightPointCycle U hU b) = fieldRightPointCochain U b := by
  unfold fieldRightPointCycle
  exact (singularFieldCochains R X).iCycles_moduleCatCyclesMk _ _ _ _ _

/-- Projection of the shuffle product with a singular vertex in the first
factor. -/
theorem fieldShufflePair_project_snd {X Y : TopCat.{0}} {q : ℕ}
    (a : (TopCat.toSSet.obj X) _⦋0⦌) (b : (TopCat.toSSet.obj Y) _⦋q⦌) :
    fieldShufflePair ((TopCat.toSSet.obj X).ιChainComplex a)
        ((TopCat.toSSet.obj Y).ιChainComplex b) q ≫
      ((singularChains R).map (snd X Y)).f q =
      (λ_ (fieldCoeff R)).hom ≫ (TopCat.toSSet.obj Y).ιChainComplex b := by
  unfold fieldShufflePair RelativeProduct.tensorChain
  rw [singularCrossProduct_def, dite_eq_left (zero_add q)]
  simp only [Category.assoc, HomologicalComplex.comp_f]
  have hc := congrArg (fun h => h.f q)
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).map
        (λ_ (fieldCoeff R)).hom).naturality (snd X Y))
  simp only [HomologicalComplex.comp_f] at hc
  erw [← hc]
  have hp := TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd
    (fieldCoeff R) (fieldCoeff R) a b
  erw [reassoc_of% hp]
  exact SSet.ιChainComplex_chainComplexFunctor_map_app_f (C := ModuleCat.{0} R) (λ_ (fieldCoeff R)).hom b

/-- The shuffle pairing with a singular point in the first factor equals evaluation
of the pulled-back cochain on the slice fixing that point. -/
theorem fieldIntersectionEval_left_vertex {X Y : TopCat.{0}} {q : ℕ}
    (U : (fieldChains R (X ⊗ Y)).X q ⟶ (fieldCoeff R))
    (a : (TopCat.toSSet.obj X) _⦋0⦌) (b : (TopCat.toSSet.obj Y) _⦋q⦌) :
    fieldIntersectionEval U ((TopCat.toSSet.obj X).ιChainComplex a)
        ((TopCat.toSSet.obj Y).ιChainComplex b) =
      (((singularChains R).map
        (fixingFirst X Y (TopCat.toSSetObj₀Equiv a))).f q ≫ U)
        ((TopCat.toSSet.obj Y).ιChainComplex (R := (fieldCoeff R)) b 1) := by
  let E := TopCat.of PUnit
  let e : Y ⟶ E ⊗ Y := fixingFirst E Y PUnit.unit
  let f : E ⟶ X := TopCat.ofHom (ContinuousMap.const _ (TopCat.toSSetObj₀Equiv a))
  let p : (TopCat.toSSet.obj E) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm PUnit.unit
  have hs : snd E Y ≫ e = 𝟙 (E ⊗ Y) := by
    ext z; rfl
  have he : e ≫ (f ⊗ₘ 𝟙 Y) = fixingFirst X Y (TopCat.toSSetObj₀Equiv a) := by
    ext z <;> rfl
  have ha : (TopCat.toSSet.map f).app _ p = a := by
    apply TopCat.toSSetObj₀Equiv.injective
    rw [TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app]
    rfl
  let C := singularChains R
  let P : (fieldCoeff R) ⟶ (fieldChains R E).X 0 := (TopCat.toSSet.obj E).ιChainComplex p
  let Q : (fieldCoeff R) ⟶ (fieldChains R Y).X q := (TopCat.toSSet.obj Y).ιChainComplex b
  have hpa : P ≫ (C.map f).f 0 = (TopCat.toSSet.obj X).ιChainComplex a := by
    dsimp only [P, C]
    rw [show ((singularChains R).map f).f 0 =
      (SSet.chainComplexMap (TopCat.toSSet.map f) (fieldCoeff R)).f 0 by rfl,
      SSet.ι_chainComplexMap_f, ha]
  have hp := congrArg (· ≫ (C.map e).f q) (fieldShufflePair_project_snd p b)
  change (fieldShufflePair P Q q ≫ (C.map (snd E Y)).f q) ≫ (C.map e).f q =
    ((λ_ (fieldCoeff R)).hom ≫ Q) ≫ (C.map e).f q at hp
  rw [Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp, hs] at hp
  erw [C.map_id, HomologicalComplex.id_f, Category.comp_id] at hp
  have hmap := fieldShufflePair_map f (𝟙 Y) P Q q
  change fieldShufflePair P Q q ≫ (C.map (f ⊗ₘ 𝟙 Y)).f q =
    fieldShufflePair (P ≫ (C.map f).f 0) (Q ≫ (C.map (𝟙 Y)).f q) q at hmap
  erw [C.map_id, HomologicalComplex.id_f, Category.comp_id, hpa] at hmap
  unfold fieldIntersectionEval
  rw [← hmap, hp]
  simp only [Category.assoc]
  have hc : (C.map e).f q ≫ (C.map (f ⊗ₘ 𝟙 Y)).f q =
      (C.map (fixingFirst X Y (TopCat.toSSetObj₀Equiv a))).f q := by
    rw [← HomologicalComplex.comp_f, ← C.map_comp, he]
  erw [reassoc_of% hc]
  change (((λ_ (fieldCoeff R)).hom ≫ Q ≫
    (C.map (fixingFirst X Y (TopCat.toSSetObj₀Equiv a))).f q ≫ U)
      ((1 : R) ⊗ₜ[R] (1 : R))) =
    ((C.map (fixingFirst X Y (TopCat.toSSetObj₀Equiv a))).f q ≫ U) (Q 1)
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul,
    ModuleCat.comp_apply]

end TopComb.TopologicalPach
