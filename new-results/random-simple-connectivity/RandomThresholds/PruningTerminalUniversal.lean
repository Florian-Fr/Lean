import RandomThresholds.PruningTerminalWordGroup

/-! Genuine original terminal universal cover, after contracting all
actual normalization connector stars. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI AbstractSimplicialComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]
variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)
noncomputable section
local instance : DecidableEq (X.TerminalChord A hA) := Classical.decEq _
local instance : DecidableEq (X.TerminalDeckGroup A hA) := Classical.decEq _

def terminalCover := X.voltageCover (X.terminalVoltage A hA) (X.terminalVoltage_face A hA)

theorem terminalCover_connected (hTree : A.IsTree)
    (hc : ∀ u v : V, ∃ w, X.Walk u v w) (b c : X.TerminalDeckGroup A hA × V) :
    ∃ w, (X.terminalCover A hA).Walk b c w := by
  obtain ⟨g,u⟩ := b
  obtain ⟨h,v⟩ := c
  obtain ⟨w,hw⟩ := hc u v
  let φ := X.terminalVoltage A hA
  obtain ⟨q,hq⟩ := (X.terminalWordGroupEquiv A hA hTree u).surjective
    (g⁻¹ * h * (wordValue φ w)⁻¹)
  rw [X.terminalWordGroupEquiv_apply] at hq
  obtain ⟨z,hz,rfl⟩ : ∃ (z : List (Dart E)) (hz : X.Walk u u z), WordClass.mk hz = q := by
    induction q using Quotient.inductionOn with
    | _ q => exact ⟨q.1,q.2,rfl⟩
  have hval : g * wordValue φ (z++w) = h := by
    rw [wordValue_append]
    change wordValue φ z = _ at hq
    rw [hq]
    group
  have h := X.liftWalk φ (X.terminalVoltage_face A hA) (hz.append hw) g
  rw [hval] at h
  exact ⟨_,h⟩

theorem terminalCover_null (hTree : A.IsTree) {b : X.TerminalDeckGroup A hA × V}
    {w : List (Dart (X.TerminalDeckGroup A hA × E))}
    (hw : (X.terminalCover A hA).Walk b b w) : (X.terminalCover A hA).PathRel b b w [] := by
  let φ := X.terminalVoltage A hA
  have hq := X.cover_walk_eq_lift φ (X.terminalVoltage_face A hA) hw
  have hv := X.project_cover_walk φ (X.terminalVoltage_face A hA) hw
  have hval : wordValue φ (w.map projectCoverDart) = 1 :=
    mul_left_cancel (hq.2.symm.trans (mul_one b.1).symm)
  have he : WordClass.mk hv = WordClass.id b.2 := by
    apply (X.terminalWordGroupEquiv A hA hTree b.2).injective
    rw [X.terminalWordGroupEquiv_apply, X.terminalWordGroupEquiv_apply]
    exact hval
  have hp := X.lift_pathRel φ (X.terminalVoltage_face A hA)
    (WordClass.eq_of_mk hv (.nil _) he) b.1
  rw [← hq.1,← hq.2] at hp
  exact hp

variable [DecidableEq E] [DecidableEq F]

/-- The original terminal base has an actual simply connected covering
space obtained by the explicit graph-of-spaces group voltage. -/
theorem terminalCover_realization (hTree : A.IsTree) (b : V)
    (hc : ∀ u v : V, ∃ w, X.Walk u v w) :
    SimplyConnectedSpace (X.terminalCover A hA).barycentric.Realization :=
  (X.terminalCover A hA).realization_simplyConnected_of_words (1,b)
    (X.terminalCover_connected A hA hTree hc _) (fun _ h => X.terminalCover_null A hA hTree h)

theorem terminalCover_isCoveringMap :
    IsCoveringMap (X.voltageRealizationCover (X.terminalVoltage A hA) (X.terminalVoltage_face A hA)) :=
  X.voltageRealization_isCoveringMap _ _

#print axioms terminalCover_connected
#print axioms terminalCover_null
#print axioms terminalCover_realization
#print axioms terminalCover_isCoveringMap
end
end RandomThresholds.TriComplex
