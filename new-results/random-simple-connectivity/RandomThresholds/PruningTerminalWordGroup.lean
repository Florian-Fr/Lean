import RandomThresholds.PruningCellRelabel

/-! The original terminal complex has the genuine free product of its
normalized connected-component groups and connector-chord groups.
The isomorphism is evaluation by the explicit terminal voltage. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI
variable {V E F : Type} (X : TriComplex V E F)
variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]
variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)
noncomputable section
local instance : DecidableEq (X.TerminalChord A hA) := Classical.decEq _

theorem pointVoltage_leg (v : X.PointVertex) :
    X.pointAssembly.evalClass (X.pointVoltage A hA) (X.pointVoltage_face A hA) (X.pointLeg v) =
      X.pointPotential A hA v := by
  cases v with
  | inl _ => rfl
  | inr n =>
    change wordValue (X.pointVoltage A hA) [(.inr n,false)] = _
    simp [pointPotential,dartValue]

theorem terminalVoltage_liftDart (d : Dart E) :
    X.pointAssembly.evalClass (X.pointVoltage A hA) (X.pointVoltage_face A hA) (X.pointLiftDart d) =
      dartValue (X.terminalVoltage A hA) d := by
  unfold pointLiftDart
  simp only [X.pointAssembly.evalClass_comp,X.pointAssembly.evalClass_inv,X.pointVoltage_leg]
  rw [X.terminalVoltage_dart]
  change _ * (wordValue (X.pointVoltage A hA) [(.inl d.1,d.2)] * _) = _
  simp only [wordValue_cons,wordValue_nil,mul_one,mul_assoc]
  exact congrArg (fun k => X.pointPotential A hA (.inr (X.normalEndpoint d.1 d.2)) *
    (dartValue (X.pointVoltage A hA) (.inl d.1,d.2) * k⁻¹))
      (X.pointVoltage_leg A hA (.inr (X.normalEndpoint d.1 (!d.2))))

theorem terminalVoltage_liftClass {a b : V} (q : X.WordClass a b) :
    X.pointAssembly.evalClass (X.pointVoltage A hA) (X.pointVoltage_face A hA)
      (X.pointLiftMorphism.mapClass q) =
      X.evalClass (X.terminalVoltage A hA) (X.terminalVoltage_face A hA) q := by
  induction q using Quotient.inductionOn with
  | _ q =>
    obtain ⟨w,hw⟩ := q
    change X.pointAssembly.evalClass _ _ (X.pointLiftMorphism.mapClass (WordClass.mk hw)) =
      X.evalClass _ _ (WordClass.mk hw)
    induction hw with
    | nil => rfl
    | cons d hw ih =>
      change X.pointAssembly.evalClass _ _ (X.pointLiftMorphism.mapClass
        ((WordClass.ofDart d).comp (WordClass.mk hw))) = X.evalClass _ _
        ((WordClass.ofDart d).comp (WordClass.mk hw))
      rw [VertexWordMorphism.mapClass_comp,X.pointAssembly.evalClass_comp,
        VertexWordMorphism.mapClass_ofDart,X.evalClass_comp,ih]
      change X.pointAssembly.evalClass _ _ (X.pointLiftDart d) * _ =
        X.evalClass _ _ (WordClass.ofDart d) * _
      rw [X.terminalVoltage_liftDart]
      change _ = wordValue _ [d] * _
      simp

theorem pointVoltage_relabelClass {a b : X.PointVertex} (q : X.pointAssembly.WordClass a b) :
    (X.terminalGraphAssembly A hA).evalClass (X.terminalAssemblyVoltage A hA)
      (graphVoltage_face X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot
        X.terminalRootPaths A (fun j : X.TerminalChord A hA => X.terminalSrc j.1)
        (fun j : X.TerminalChord A hA => X.terminalDst j.1) (X.terminalPorts A hA))
      ((X.terminalCellRelabel A hA).symm.mapClass q) =
      X.pointAssembly.evalClass (X.pointVoltage A hA) (X.pointVoltage_face A hA) q := by
  induction q using Quotient.inductionOn with
  | _ q =>
    change wordValue (X.terminalAssemblyVoltage A hA) (q.1.map (X.terminalCellRelabel A hA).symm.dart) =
      wordValue (X.pointVoltage A hA) q.1
    induction q.1 with
    | nil => rfl
    | cons d w ih =>
      rw [List.map_cons,wordValue_cons,wordValue_cons,ih]
      rfl

/-- Actual terminal evaluation identifies the original normalized point
gluing group with the genuine indexed free product, not just a quotient. -/
def terminalWordGroupEquiv (hTree : A.IsTree) (b : V) :
    X.WordClass b b ≃* X.TerminalDeckGroup A hA :=
  (X.pointAssemblyWordEquiv b).trans
    (((X.terminalCellRelabel A hA).symm.wordEquiv (.inl b)).trans
      (graphFreeProductEquiv X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot
        X.terminalRootPaths A (fun j : X.TerminalChord A hA => X.terminalSrc j.1)
        (fun j : X.TerminalChord A hA => X.terminalDst j.1) (X.terminalPorts A hA) hTree _))

theorem terminalWordGroupEquiv_apply (hTree : A.IsTree) (b : V) (q : X.WordClass b b) :
    X.terminalWordGroupEquiv A hA hTree b q =
      X.evalClass (X.terminalVoltage A hA) (X.terminalVoltage_face A hA) q := by
  change (X.terminalGraphAssembly A hA).evalClass (X.terminalAssemblyVoltage A hA)
    (graphVoltage_face X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot
      X.terminalRootPaths A (fun j : X.TerminalChord A hA => X.terminalSrc j.1)
      (fun j : X.TerminalChord A hA => X.terminalDst j.1) (X.terminalPorts A hA))
    ((X.terminalCellRelabel A hA).symm.mapClass (X.pointLiftMorphism.mapClass q)) = _
  rw [X.pointVoltage_relabelClass,X.terminalVoltage_liftClass]

#print axioms terminalWordGroupEquiv
#print axioms terminalWordGroupEquiv_apply
end
end RandomThresholds.TriComplex
