module

public import TopologicalFLM.AlgorithmBudget

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Postnikov CategoryTheory MonoidalCategory TauCeti Topology
attribute [local instance 1500] ModuleCat.instLinear
variable {F X Y Z : Type} [Field F] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {V : Type} (K : AbstractSimplicialComplex V)

abbrev RF (F : Type) [Field F] := ModuleCat.of F F
abbrev HF (F X : Type) [Field F] [TopologicalSpace X] (q) := H X (RF F) q
def restrict {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X,Y)) (F : Type) [Field F] (q) :=
  (pull g (RF F) q).hom
def inclusion (n : ℕ) : C((K.skeleton n).Realization,K.Realization) :=
  ⟨AbstractSimplicialComplex.realizationMap (K.skeleton_le n),AbstractSimplicialComplex.continuous_realizationMap _⟩
theorem restrict_comp (f : C(X,Y)) (g : C(Y,Z)) (q : ℕ) :
    ⇑(restrict (g.comp f) F q) = (restrict f F q) ∘ (restrict g F q) :=
  funext (pull_comp f g _ _)
theorem restrict_homeo (e : X ≃ₜ Y) (q) : Function.Bijective (restrict (e : C(X,Y)) F q) := by
  have a : (e.symm : C(Y,X)).comp (e : C(X,Y)) = ContinuousMap.id X := by ext;simp
  have b : (e : C(X,Y)).comp (e.symm : C(Y,X)) = ContinuousMap.id Y := by ext;simp
  have ha := restrict_comp (F := F) (e : C(X,Y)) (e.symm : C(Y,X)) q
  have hb := restrict_comp (F := F) (e.symm : C(Y,X)) (e : C(X,Y)) q
  rw [a] at ha;rw [b] at hb
  refine ⟨Function.LeftInverse.injective (g := restrict (e.symm : C(Y,X)) F q) ?_,
    Function.RightInverse.surjective (g := restrict (e.symm : C(Y,X)) F q) ?_⟩
  · intro x;simpa [restrict,pull,Function.comp_def] using (congrFun hb x).symm
  intro x;simpa [restrict,pull,Function.comp_def] using (congrFun ha x).symm

theorem restriction [Fintype V] (q D : ℕ) (hq : q ≤ D) :
    Function.Bijective (restrict (inclusion K (D+1)) F q) := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let := K.realizationCWComplex
  let C : Set K.Realization := Set.univ
  have eq : Set.range (AbstractSimplicialComplex.realizationMap (K.skeleton_le (D+1))) =
      Truncated.sk C (D+1) := by
    rw [K.range_realizationMap_skeleton]
    unfold Truncated.sk C
    rw [K.skeletonLT_realizationCWComplex];simp only [ENat.natCast_le_natCast]
  let e := ((AbstractSimplicialComplex.isClosedEmbedding_realizationMap (K.skeleton_le (D+1))).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr eq)
  let t := Homeomorph.Set.univ K.Realization
  let i := Truncated.inc C (D+1)
  have h : inclusion K (D+1) = ((t : C(C,K.Realization)).comp i).comp (e : C(_, _)) := by rfl
  rw [h,restrict_comp,restrict_comp]
  have : IsIso (pull i (RF F) q) := skeleton_cohomology C _ hq
  have hi : Function.Bijective (restrict i F q) :=
    ⟨(ModuleCat.mono_iff_injective (pull i (RF F) q)).mp inferInstance,
      (ModuleCat.epi_iff_surjective (pull i (RF F) q)).mp inferInstance⟩
  exact (restrict_homeo e _).comp (hi.comp (restrict_homeo t _))

variable {p q d : ℕ}
def prod (h : p+q=d) (x : HF F X p) (y : HF F X q) : ↥(HF F X d) :=
  (TopCat.of X).singularCup F (λ_ (RF F)).inv (λ_ (RF F)).hom p q d h x y
theorem prod_map (f : C(X,Y)) (h : p+q=d) (x : HF F Y p) (y : HF F Y q) :
    restrict f F d (prod h x y) = prod h (restrict f F p x) (restrict f F q y) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) F (λ_ (RF F)).inv (λ_ (RF F)).hom p q d h x y).symm
theorem field_vanishes {m d} (W : Sampling.FiniteModel.{0} m) (hm : m < d) :
    Subsingleton (HF F W.set d) :=
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty_cell_gt W.set _ _ W.dim hm)
end TopologicalFLM.Algorithms
