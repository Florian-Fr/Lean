import RandomThresholds.PruningVoltageMorphism

/-! Extend the actual terminal voltage backward through an actual
elementary free-pair collapse, preserving all retained edge voltages
and all faithful loop evaluation. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
variable {V E F G : Type*} [Group G]
variable {X : TriComplex V E F} (p : X.FreePair)
variable (ψ : p.EKeep → G) (hψ : ∀ f : p.FKeep, wordValue ψ (p.collapse.faceWord f) = 1)

noncomputable def FreePair.extendVoltage : E → G := p.retraction.pullVoltage ψ hψ

theorem FreePair.extendVoltage_face (f : F) :
    wordValue (p.extendVoltage ψ hψ) (X.faceWord f) = 1 :=
  p.retraction.pullVoltage_face ψ hψ f

/-- All surviving actual edges keep the exact same group voltage. -/
theorem FreePair.extendVoltage_kept (e : p.EKeep) :
    p.extendVoltage ψ hψ e.1 = ψ e := by
  unfold FreePair.extendVoltage
  apply p.retraction.pullVoltage_kept ψ hψ rfl rfl
  exact p.replaceDart_of_kept (e.1,false) e.2

theorem FreePair.retraction_word_bijective (b : V) :
    Function.Bijective (p.retraction.mapClass (a := b) (b := b)) := by
  have hl : Function.LeftInverse (p.inclusion.toWordMorphism.mapClass (a := b) (b := b)) p.retraction.mapClass :=
    p.retraction.left_inverse_of_darts p.inclusion.toWordMorphism p.inclusion_retraction_dart
  have hr : Function.RightInverse (p.inclusion.toWordMorphism.mapClass (a := b) (b := b)) p.retraction.mapClass :=
    p.inclusion.toWordMorphism.left_inverse_of_darts p.retraction p.retraction_inclusion_dart
  exact ⟨hl.injective,hr.surjective⟩

theorem FreePair.extendVoltage_eval_bijective (b : V)
    (h : Function.Bijective (p.collapse.evalClass ψ hψ (a := b) (b := b))) :
    Function.Bijective (X.evalClass (p.extendVoltage ψ hψ) (p.extendVoltage_face ψ hψ) (a := b) (b := b)) :=
  p.retraction.pullVoltage_eval_bijective ψ hψ b (p.retraction_word_bijective b) h

#print axioms FreePair.extendVoltage_kept
#print axioms FreePair.extendVoltage_eval_bijective
end RandomThresholds.TriComplex
