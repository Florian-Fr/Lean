module

public import TopComb.Cech.TorsorMonodromy
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality

@[expose] public section

/-!
# Homology classes of loops

* `TopComb.Cech.loopHomology_eq_of_freeHomotopy`: freely homotopic loops have the same class in the
  first homology group.
* `TopComb.Cech.loopHomology_trans`: the class of a composition of loops.
* `TopComb.Cech.map_loopHomology`: the image of the class of a loop under a map.
-/

noncomputable section

open Set Topology CategoryTheory TauCeti
open scoped unitInterval

namespace TopComb.Cech

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Freely homotopic loops have the same homology class.** -/
theorem loopHomology_eq_of_freeHomotopy (F : C(I × I, X)) (hF : ∀ r, F (0, r) = F (1, r)) {x y : X}
    (γ : Path x x) (γ' : Path y y) (hγ : ∀ s, γ s = F (s, 0)) (hγ' : ∀ s, γ' s = F (s, 1)) :
    loopHomology γ = loopHomology γ' := by
  let f : C(I, TopCat.of X) := ⟨fun s => F (s, 0), F.continuous.comp (by fun_prop)⟩
  let g : C(I, TopCat.of X) := ⟨fun s => F (s, 1), F.continuous.comp (by fun_prop)⟩
  let H : f.Homotopy g := ⟨F.comp ContinuousMap.prodSwap, fun _ => rfl, fun _ => rfl⟩
  let p : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H p
  have h1 := HurewiczOne.pathChain_sub_mem_boundaries₁_of_homotopy K
  have h2 := HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁ (p.map (map_continuous f))
    (H.evalAt 1)
  have h3 := HurewiczOne.pathChain_add_sub_trans_mem_boundaries₁ (H.evalAt 0)
    (p.map (map_continuous g))
  have h4 : (H.evalAt 1).toContinuousMap = (H.evalAt 0).toContinuousMap :=
    ContinuousMap.ext fun r => (hF r).symm
  have h5 : (p.map (map_continuous f)).toContinuousMap =
      (γ : Path (X := TopCat.of X) x x).toContinuousMap := ContinuousMap.ext fun s => (hγ s).symm
  have h6 : (p.map (map_continuous g)).toContinuousMap =
      (γ' : Path (X := TopCat.of X) y y).toContinuousMap := ContinuousMap.ext fun s => (hγ' s).symm
  refine congrArg _ ((HurewiczOne.loopClass_eq_iff (X := TopCat.of X) γ γ').2 ?_)
  rw [← h5, ← h6]
  rw [h4] at h2
  convert sub_mem (add_mem h2 h1) h3 using 1
  abel

/-- The class of a composition of loops. -/
theorem loopHomology_trans {x : X} (γ γ' : Path x x) :
    loopHomology (γ.trans γ') = loopHomology γ + loopHomology γ' :=
  (congrArg _ (HurewiczOne.loopClass_trans (X := TopCat.of X) γ γ')).trans (map_add _ _ _)

/-- **The image of the class of a loop.** -/
theorem map_loopHomology (f : C(X, Y)) {x : X} (γ : Path x x) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom (loopHomology γ) =
        loopHomology (γ.map f.continuous) :=
  ContinuousMap.singularHomologyMap_loopClass f γ

end TopComb.Cech
