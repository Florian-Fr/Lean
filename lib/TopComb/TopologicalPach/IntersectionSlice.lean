module

public import TopComb.TopologicalPach.IntersectionChain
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

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The cochain obtained by pairing all chains in the first factor with a fixed
zero-chain in the second factor. -/
def rightPointCochain {X Y : TopCat.{0}} {d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    (b : coeffTwo ⟶ (schains Y).X 0) : (schains X).X d ⟶ coeffTwo :=
  ModuleCat.ofHom (U.hom ∘ₗ ((singularCrossProduct (ZMod 2) X Y).f d).hom ∘ₗ
    (ιTensorObj (schains X) (schains Y) d 0 d (add_zero d)).hom ∘ₗ
      ((TensorProduct.mk (ZMod 2) ((schains X).X d) ((schains Y).X 0)).flip (b 1)))

theorem rightPointCochain_eval {X Y : TopCat.{0}} {d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    (a : coeffTwo ⟶ (schains X).X d) (b : coeffTwo ⟶ (schains Y).X 0) :
    rightPointCochain U b (a 1) = intersectionEval U a b := by
  unfold rightPointCochain intersectionEval shufflePair RelativeProduct.tensorChain
  rw [dite_eq_left (add_zero d)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rfl

theorem rightPointCochain_closed {X Y : TopCat.{0}} {d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    (hU : (schains (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (b : coeffTwo ⟶ (schains Y).X 0) :
    (schains X).d (d+1) d ≫ rightPointCochain U b = 0 := by
  apply SSet.chainComplex_hom_ext
  intro a
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (((TopCat.toSSet.obj X).ιChainComplex (R := coeffTwo) a ≫
    (schains X).d (d+1) d) ≫ rightPointCochain U b) 1 = 0
  rw [ModuleCat.comp_apply, rightPointCochain_eval]
  have h := intersectionEval_boundary (by omega : (d+1)+0=d+1) U hU
    ((TopCat.toSSet.obj X).ιChainComplex a) b
  rw [ChainComplex.next_nat_succ, ChainComplex.next_nat_zero] at h
  rw [h]
  unfold intersectionEval shufflePair RelativeProduct.tensorChain
  rw [dite_eq_right (by omega : ¬ (d+1)+0=d), zero_comp, zero_comp]
  rfl

/-- The singular cochain complex with mod-two coefficients. -/
abbrev singularTwoCochains (X : TopCat.{0}) :=
  (schains X).linearYonedaObj (ZMod 2) coeffTwo

/-- The point cochain as an actual cocycle of the singular cochain complex. -/
def rightPointCycle {X Y : TopCat.{0}} {d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    (hU : (schains (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (b : coeffTwo ⟶ (schains Y).X 0) :
    (singularTwoCochains X).cycles d :=
  (singularTwoCochains X).moduleCatCyclesMk (rightPointCochain U b) (d+1) (by simp)
    (by rw [TauCeti.ChainComplex.linearYonedaObj_d_apply]; exact rightPointCochain_closed U hU b)

theorem rightPointCycle_rep {X Y : TopCat.{0}} {d : ℕ}
    (U : (schains (X ⊗ Y)).X d ⟶ coeffTwo)
    (hU : (schains (X ⊗ Y)).d (d+1) d ≫ U = 0)
    (b : coeffTwo ⟶ (schains Y).X 0) :
    (singularTwoCochains X).iCycles d (rightPointCycle U hU b) = rightPointCochain U b := by
  unfold rightPointCycle
  exact (singularTwoCochains X).iCycles_moduleCatCyclesMk _ _ _ _ _

/-- Projection of the shuffle product with a singular vertex in the first
factor. -/
theorem shufflePair_project_snd {X Y : TopCat.{0}} {q : ℕ}
    (a : (TopCat.toSSet.obj X) _⦋0⦌) (b : (TopCat.toSSet.obj Y) _⦋q⦌) :
    shufflePair ((TopCat.toSSet.obj X).ιChainComplex a)
        ((TopCat.toSSet.obj Y).ιChainComplex b) q ≫
      ((singularChains (ZMod 2)).map (snd X Y)).f q =
      (λ_ coeffTwo).hom ≫ (TopCat.toSSet.obj Y).ιChainComplex b := by
  unfold shufflePair RelativeProduct.tensorChain
  rw [singularCrossProduct_def, dite_eq_left (zero_add q)]
  simp only [Category.assoc, HomologicalComplex.comp_f]
  have hc := congrArg (fun h => h.f q)
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).map
        (λ_ coeffTwo).hom).naturality (snd X Y))
  simp only [HomologicalComplex.comp_f] at hc
  erw [← hc]
  have hp := TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd
    coeffTwo coeffTwo a b
  erw [reassoc_of% hp]
  exact SSet.ιChainComplex_chainComplexFunctor_map_app_f (C := ModuleCat.{0} (ZMod 2)) (λ_ coeffTwo).hom b

/-- The slice that fixes the first factor. -/
def fixingFirst (X Y : TopCat.{0}) (x : X) : Y ⟶ X ⊗ Y :=
  TopCat.ofHom ⟨fun y => (x,y), continuous_const.prodMk continuous_id⟩

/-- The shuffle pairing with a singular point in the first factor equals evaluation
of the pulled-back cochain on the slice fixing that point. -/
theorem intersectionEval_left_vertex {X Y : TopCat.{0}} {q : ℕ}
    (U : (schains (X ⊗ Y)).X q ⟶ coeffTwo)
    (a : (TopCat.toSSet.obj X) _⦋0⦌) (b : (TopCat.toSSet.obj Y) _⦋q⦌) :
    intersectionEval U ((TopCat.toSSet.obj X).ιChainComplex a)
        ((TopCat.toSSet.obj Y).ιChainComplex b) =
      (((singularChains (ZMod 2)).map
        (fixingFirst X Y (TopCat.toSSetObj₀Equiv a))).f q ≫ U)
        ((TopCat.toSSet.obj Y).ιChainComplex (R := coeffTwo) b 1) := by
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
  let C := singularChains (ZMod 2)
  let P : coeffTwo ⟶ (schains E).X 0 := (TopCat.toSSet.obj E).ιChainComplex p
  let Q : coeffTwo ⟶ (schains Y).X q := (TopCat.toSSet.obj Y).ιChainComplex b
  have hpa : P ≫ (C.map f).f 0 = (TopCat.toSSet.obj X).ιChainComplex a := by
    dsimp only [P, C]
    rw [show ((singularChains (ZMod 2)).map f).f 0 =
      (SSet.chainComplexMap (TopCat.toSSet.map f) coeffTwo).f 0 by rfl,
      SSet.ι_chainComplexMap_f, ha]
  have hp := congrArg (· ≫ (C.map e).f q) (shufflePair_project_snd p b)
  change (shufflePair P Q q ≫ (C.map (snd E Y)).f q) ≫ (C.map e).f q =
    ((λ_ coeffTwo).hom ≫ Q) ≫ (C.map e).f q at hp
  rw [Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp, hs] at hp
  erw [C.map_id, HomologicalComplex.id_f, Category.comp_id] at hp
  have hmap := shufflePair_map f (𝟙 Y) P Q q
  change shufflePair P Q q ≫ (C.map (f ⊗ₘ 𝟙 Y)).f q =
    shufflePair (P ≫ (C.map f).f 0) (Q ≫ (C.map (𝟙 Y)).f q) q at hmap
  erw [C.map_id, HomologicalComplex.id_f, Category.comp_id, hpa] at hmap
  unfold intersectionEval
  rw [← hmap, hp]
  simp only [Category.assoc]
  have hc : (C.map e).f q ≫ (C.map (f ⊗ₘ 𝟙 Y)).f q =
      (C.map (fixingFirst X Y (TopCat.toSSetObj₀Equiv a))).f q := by
    rw [← HomologicalComplex.comp_f, ← C.map_comp, he]
  erw [reassoc_of% hc]
  rfl

end TopComb.TopologicalPach
