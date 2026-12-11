module

public import TopologicalFLM.SingularFaceMap
public import TopologicalFLM.CohomologyUnit

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open CategoryTheory MonoidalCategory TauCeti FieldMatrix
open Height (Sing)
attribute [local instance 1500] ModuleCat.instLinear
set_option backward.isDefEq.respectTransparency false
variable {F V : Type} [Field F] [LinearOrder V] {K : AbstractSimplicialComplex V}
variable (fs : List (List V)) (h : Presentation fs) (carried : ∀ w ∈ fs, w.toFinset ∈ K)

abbrev cycleWord (d : ℕ) (z : (singularCx F K.Realization).cycles d) :=
  pullWord d ((singularCx F K.Realization).iCycles d z)

theorem singularToFaces_value (d : ℕ) (z : (singularCx F K.Realization).cycles d) :
    (singularToFaces fs h carried d ((singularCx F K.Realization).homologyπ d z)).val =
      (B F fs d).mkQ (wordVec fs d (cycleWord d z)) := by
  rw [singularToFaces_π];rfl

theorem singularToFaces_unit :
    singularToFaces fs h carried 0 (canonicalUnit F K.Realization) = classOf fs 0 _ (constant_closed fs h) := by
  apply Subtype.ext
  rw [canonicalUnit,singularToFaces_value]
  apply congrArg (B F fs 0).mkQ
  funext j
  simp only [wordVec,read_map,cycleWord,TopCat.iCycles_constSingularCocycle]
  have hw := mem_level.mp (List.get_mem (level fs 0) j)
  unfold pullWord
  rw [dite_eq_left (And.intro hw.2 (carried _ hw.1)),cochainValuesEquiv_apply,← ModuleCat.comp_apply,
    SSet.ιChainComplex_constCochain]
  rfl

theorem singularToFaces_cup (a b : ℕ) (z : (singularCx F K.Realization).cycles a) (w : (singularCx F K.Realization).cycles b) :
    (singularToFaces fs h carried (a+b) ((TopCat.of K.Realization).singularCup F (λ_ (RF F)).inv (λ_ (RF F)).hom
      a b (a+b) rfl ((singularCx F K.Realization).homologyπ a z) ((singularCx F K.Realization).homologyπ b w))).val =
      (B F fs (a+b)).mkQ (wordVec fs (a+b) (cup a (cycleWord a z) (cycleWord b w))) := by
  apply (congrArg (fun y => (singularToFaces fs h carried (a+b) y).val)
    (TopCat.singularCup_homologyπ (TopCat.of K.Realization) F (λ_ (RF F)).inv (λ_ (RF F)).hom a b (a+b) rfl z w)).trans
  apply (singularToFaces_value fs h carried (a+b) _).trans
  apply congrArg (B F fs (a+b)).mkQ
  funext j
  simp only [wordVec,read_map,cycleWord,TauCeti.ChainComplex.iCycles_cupCycles]
  have hw := mem_level.mp (List.get_mem (level fs (a+b)) j)
  exact pull_cup a b _ _ _ hw.2 (carried _ hw.1)

include h in
theorem value_vec (d : ℕ) (x : List F) :
    wordVec fs d (value (level fs d) x) = read (faceWidth fs d) x := by
  funext j;rw [wordVec,read_map,value_eq,eval_get _ (level_nodup h _)]

include h carried in
theorem cycleWord_closed (d : ℕ) (z : (singularCx F K.Realization).cycles d) :
    Closed fs d (cycleWord d z) := by
  have hz := (cycles_iff ..).mp (pull_cycle fs h carried d z)
  intro w hw
  have e := delta_congr (F := F) w (fun i => eval_write _ (level_nodup h _) (cycleWord d z) (deleted_face h hw i))
  exact e.symm.trans (hz w hw)

theorem value_closed (d : ℕ) (x : List F) (hx : read _ x ∈ Z F fs d) : Closed fs d (value (level fs d) x) := by
  rw [funext (value_eq (level fs d) x)]
  exact (cycles_iff ..).mp hx

/-- Bijectivity of the canonical linear restriction already implies the required algebra comparison. -/
def comparisonOfBijective (bij : ∀ d, Function.Bijective (singularToFaces (F := F) fs h carried d)) :
    Comparison fs (coho (canonicalUnit F K.Realization)) h := by
  let L := fun d => LinearEquiv.ofBijective (singularToFaces fs h carried d) (bij d)
  refine { equiv := fun d => (L d).symm, unit := ?_, product := ?_ }
  · apply (L 0).injective
    exact ((L 0).apply_symm_apply _).trans (singularToFaces_unit fs h carried).symm
  intro a b v w hv hw
  apply (L (a+b)).injective
  apply ((L (a+b)).apply_symm_apply _).trans
  obtain ⟨z,ez⟩ := (singularCx F K.Realization).moduleCat_homologyπ_surjective a ((L a).symm (classOf fs a _ hv))
  obtain ⟨y,ey⟩ := (singularCx F K.Realization).moduleCat_homologyπ_surjective b ((L b).symm (classOf fs b _ hw))
  simp only [coho]
  apply Subtype.ext
  let prod := (TopCat.of K.Realization).singularCup F (λ_ (RF F)).inv (λ_ (RF F)).hom a b (a+b) rfl
  apply Eq.trans _ (congrArg (fun z => (L (a+b) z).val) (congrArg₂ (fun x y => prod x y) ez ey))
  apply Eq.trans _ (singularToFaces_cup fs h carried a b z y).symm
  have equal (d : ℕ) (x : List F) (hx : read _ x ∈ Z F fs d) (u : (singularCx F K.Realization).cycles d)
      (he : (singularCx F K.Realization).homologyπ d u = (L d).symm (classOf fs d _ hx)) :
      (B F fs d).mkQ (wordVec fs d (value (level fs d) x)) = (B F fs d).mkQ (wordVec fs d (cycleWord d u)) := by
    rw [value_vec fs h,← singularToFaces_value fs h carried]
    exact congrArg Subtype.val (((L d).apply_symm_apply (classOf fs d _ hx)).symm.trans (congrArg (L d) he).symm)
  exact cup_class_congr h a b _ _ _ _ (cycleWord_closed fs h carried a z) (value_closed fs b w hw)
    (equal a v hv z ez) (equal b w hw y ey)

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
