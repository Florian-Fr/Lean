module

public import TopologicalFLM.AffineCochainRestriction
public import TopologicalFLM.FaceBasisComparison
import all TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open CategoryTheory MonoidalCategory TauCeti
open Height (Sing)
attribute [local instance 1500] ModuleCat.instLinear
variable {F V : Type} [Field F] [LinearOrder V] {K : AbstractSimplicialComplex V}
variable (fs : List (List V)) (h : Presentation fs) (carried : ∀ w ∈ fs, w.toFinset ∈ K)

set_option backward.isDefEq.respectTransparency false in
def pullCochain (d : ℕ) : (singularCx F K.Realization).X d →ₗ[F] FieldMatrix.Vec F (faceWidth fs d) where
  toFun f := wordVec fs d (pullWord d f)
  map_add' f g := by
    funext j;simp only [wordVec,read_map,Pi.add_apply]
    classical
    unfold pullWord
    split_ifs
    · exact congrFun (map_add (cochainValuesEquiv F (RF F) (Sing K.Realization) d) f g) _
    simp
  map_smul' t f := by
    funext j;simp only [wordVec,read_map,Pi.smul_apply]
    classical
    unfold pullWord
    split_ifs
    · rfl
    simp

include h carried in
theorem pull_cycle (d : ℕ) (z : (singularCx F K.Realization).cycles d) :
    pullCochain fs d ((singularCx F K.Realization).iCycles d z) ∈ Z F fs d := by
  apply closed_write h
  intro w hw
  have e := (singularCx F K.Realization).moduleCat_d_iCycles_apply d (d+1) z
  obtain ⟨hm,hd⟩ := mem_level.mp hw
  rw [← pull_differential d _ w hd (carried w hm),e]
  classical
  unfold pullWord
  split_ifs
  · exact congrFun (map_zero (cochainValuesEquiv F (RF F) (Sing K.Realization) (d+1))) _
  rfl

def pullCycleClass (d : ℕ) : (singularCx F K.Realization).cycles d →ₗ[F] Hspace F fs d :=
  (((B F fs d).mkQ.comp (pullCochain fs d)).comp ((singularCx F K.Realization).iCycles d).hom).codRestrict
    (Hspace F fs d) (fun z => Submodule.mem_map_of_mem (pull_cycle fs h carried d z))

theorem pull_kernel (d : ℕ) : ((singularCx F K.Realization).homologyπ d).hom.ker ≤
    (pullCycleClass fs h carried d).ker := by
  intro z hz
  change (singularCx F K.Realization).homologyπ d z = 0 at hz
  apply Subtype.ext
  change (B F fs d).mkQ (pullCochain fs d ((singularCx F K.Realization).iCycles d z)) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  cases d with
  | zero =>
    obtain ⟨y,rfl⟩ := ((singularCx F K.Realization).moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp) z).mp hz
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,(singularCx F K.Realization).shape 0 0 (by simp)]
    simp
  | succ d =>
    obtain ⟨y,rfl⟩ := ((singularCx F K.Realization).moduleCat_homologyπ_eq_zero_iff (m := d) (by simp) z).mp hz
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
    have eq : pullCochain fs (d+1) ((singularCx F K.Realization).d d (d+1) y) =
        wordVec fs (d+1) (delta (pullWord d y)) := by
      funext i
      change wordVec fs _ _ i = _
      simp only [wordVec,read_map]
      have hw := (mem_level.mp (List.get_mem (level fs (d+1)) i))
      exact pull_differential d y _ hw.2 (carried _ hw.1)
    rw [eq];exact exact_differential h _ _

/-- Restriction of singular cohomology to the ordered finite face quotient. -/
def singularToFaces (d : ℕ) : HF F K.Realization d →ₗ[F] Hspace F fs d :=
  let π := ((singularCx F K.Realization).homologyπ d).hom
  let f := pullCycleClass fs h carried d
  (π.ker.liftQ f (pull_kernel fs h carried d)).comp
    (π.quotKerEquivOfSurjective ((singularCx F K.Realization).moduleCat_homologyπ_surjective d)).symm.toLinearMap

theorem singularToFaces_π (d : ℕ) (z : (singularCx F K.Realization).cycles d) :
    singularToFaces fs h carried d ((singularCx F K.Realization).homologyπ d z) = pullCycleClass fs h carried d z := by
  let π := ((singularCx F K.Realization).homologyπ d).hom
  let sur := (singularCx F K.Realization).moduleCat_homologyπ_surjective d
  have e : (π.quotKerEquivOfSurjective sur).symm (π z) = π.ker.mkQ z :=
    (π.quotKerEquivOfSurjective sur).injective (by simp [LinearMap.quotKerEquivOfSurjective_apply_mk])
  change π.ker.liftQ _ (pull_kernel fs h carried d) ((π.quotKerEquivOfSurjective sur).symm (π z)) = _
  rw [e];rfl

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
