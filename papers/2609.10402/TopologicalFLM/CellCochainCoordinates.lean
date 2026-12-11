module

public import TopologicalFLM.FaceCellWords
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import Mathlib.LinearAlgebra.Finsupp.LSum
import all TauCeti.Algebra.Homology.LinearYoneda
import all TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb

open CategoryTheory MonoidalCategory TauCeti FieldMatrix AbstractSimplicialComplex
attribute [local instance 1500] ModuleCat.instLinear
set_option backward.isDefEq.respectTransparency false
variable {V F : Type} [LinearOrder V] [Field F] {K : AbstractSimplicialComplex V}
variable {fs : Facets V} (P : OrderedPresentation fs K)

abbrev orderedCx (F : Type) [Field F] (K : AbstractSimplicialComplex V) :=
  (orderedSimplicialChainComplex K F).linearYonedaObj F (RF F)

def onCells (d : ℕ) (f : (orderedCx F K).X d) :
    ModuleCat.of F (OrderedSimplicialChain K F d) ⟶ RF F :=
  eqToHom (orderedSimplicialChainComplex_X F d).symm ≫ f

def cellValues (d : ℕ) : (orderedCx F K).X d ≃ₗ[F] (RealizationCell K d → F) :=
  ((Linear.homCongr F (eqToIso (orderedSimplicialChainComplex_X F d)) (Iso.refl (RF F))).trans
    ModuleCat.homLinearEquiv).trans (Finsupp.llift F F F (RealizationCell K d)).symm

theorem cellValues_apply (d : ℕ) (f : (orderedCx F K).X d) (c : RealizationCell K d) :
    cellValues d f c = (onCells d f).hom (Finsupp.single c 1) := by
  simp only [cellValues,LinearEquiv.trans_apply,Finsupp.llift_symm_apply]
  rfl

def tableValues (d : ℕ) : (orderedCx F K).X d ≃ₗ[F] Vec F (faceWidth fs d) :=
  (cellValues d).trans (LinearEquiv.piCongrLeft' F (fun _ => F) (indexCell P d).symm)

theorem tableValues_apply (d : ℕ) (f : (orderedCx F K).X d) (i : Fin (faceWidth fs d)) :
    tableValues P d f i = cellValues d f (indexCell P d i) := rfl

theorem eval_cellWord (d : ℕ) (f : (orderedCx F K).X d) (c : RealizationCell K d) :
    eval (level fs d) (tableValues P d f) (cellWord c) = cellValues d f c := by
  obtain ⟨i,rfl⟩ := (indexCell P d).surjective c
  rw [indexCell_word,eval_get _ (level_nodup P.presentation _)]
  rfl

theorem cellValues_d (d : ℕ) (f : (orderedCx F K).X d) (c : RealizationCell K (d+1)) :
    cellValues (d+1) ((orderedCx F K).d d (d+1) f) c =
      ∑ i : Fin (d+2), (-1:F)^i.val * cellValues d f (c.face i) := by
  have eq : onCells (d+1) ((orderedCx F K).d d (d+1) f) =
      ModuleCat.ofHom (OrderedSimplicialChain.boundary F d) ≫ onCells d f := by
    unfold onCells
    rw [TauCeti.ChainComplex.linearYonedaObj_d_apply,orderedSimplicialChainComplex_d]
    simp
  rw [cellValues_apply,eq]
  change (onCells d f).hom (OrderedSimplicialChain.boundary F d (Finsupp.single c 1)) = _
  rw [OrderedSimplicialChain.boundary_single_one,OrderedSimplicialChain.boundaryCell,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,cellValues_apply]
  rfl

theorem tableValues_d (d : ℕ) (f : (orderedCx F K).X d) (i : Fin (faceWidth fs (d+1))) :
    tableValues P (d+1) ((orderedCx F K).d d (d+1) f) i =
      delta (eval (level fs d) (tableValues P d f)) ((level fs (d+1)).get i) := by
  let c := indexCell P (d+1) i
  rw [tableValues_apply,cellValues_d,← indexCell_word P (d+1) i,delta]
  symm
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := c.vertexEmbedding)))
  intro j
  let k : Fin (d+2) := j.cast List.length_ofFn
  change (-1:F)^j.val * eval _ _ ((cellWord c).eraseIdx k.val) = (-1:F)^k.val * cellValues d f (c.face k)
  rw [cellWord_delete,eval_cellWord]
  rfl

theorem cycle_coordinates (d : ℕ) (x : Vec F (faceWidth fs d)) :
    x ∈ Z F fs d ↔ (orderedCx F K).d d (d+1) ((tableValues P d).symm x) = 0 := by
  rw [Z,cycles_iff]
  constructor
  · intro hx
    apply (tableValues P (d+1)).injective
    rw [map_zero]
    funext i
    rw [tableValues_d,LinearEquiv.apply_symm_apply]
    exact hx _ (List.get_mem _ i)
  · intro hd w hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    have e := tableValues_d P d ((tableValues P d).symm x) i
    rw [hd,map_zero,Pi.zero_apply,LinearEquiv.apply_symm_apply] at e
    exact e.symm

theorem boundary_coordinates (d : ℕ) (x : Vec F (faceWidth fs d)) :
    x ∈ B F fs d ↔ ∃ y : (orderedCx F K).X ((ComplexShape.up ℕ).prev d),
      (orderedCx F K).d _ d y = (tableValues P d).symm x := by
  cases d with
  | zero =>
    rw [boundaries_zero,Submodule.mem_bot,CochainComplex.prev_nat_zero,(orderedCx F K).shape 0 0 (by simp)]
    constructor
    · rintro rfl;exact ⟨0, by simp⟩
    · rintro ⟨y,e⟩
      exact (tableValues P 0).symm.injective (by simpa using e.symm)
  | succ d =>
    rw [CochainComplex.prev_nat_succ]
    change x ∈ space _ (incoming (level fs d) (level fs (d+1))) ↔ _
    rw [boundaries_iff]
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨(tableValues P d).symm v,(tableValues P (d+1)).injective ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      funext i
      rw [tableValues_d,LinearEquiv.apply_symm_apply,hv]
    · rintro ⟨y,hy⟩
      refine ⟨tableValues P d y,fun i => ?_⟩
      rw [← tableValues_d,hy,LinearEquiv.apply_symm_apply]

/-- The face quotient is the cohomology of the dual of the ordered simplicial chain complex. -/
def orderedCohomologyEquiv (d : ℕ) : Hspace F fs d ≃ₗ[F] (orderedCx F K).homology d := by
  let C := orderedCx F K
  let E := fun n => (tableValues (F := F) P n).toModuleIso
  let H := C.moduleCatCohomologyClassOfIso _ _ E (cycle_coordinates P) d
  have ker : H.ker = (B F fs d).comap (Z F fs d).subtype := by
    ext z
    exact C.moduleCatCohomologyClassOfIso_eq_zero_iff _ _ _ E (cycle_coordinates P) (boundary_coordinates P) d z
  exact (quotientCyclesEquiv (B F fs d) (Z F fs d)).symm.trans
    ((Submodule.quotEquivOfEq _ _ ker.symm).trans (H.quotKerEquivOfSurjective
      (C.moduleCatCohomologyClassOfIso_surjective _ _ E (cycle_coordinates P) d)))

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
