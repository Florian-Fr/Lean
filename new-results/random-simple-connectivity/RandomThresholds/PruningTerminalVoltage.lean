import RandomThresholds.PruningTerminalIncidence

/-! Exact voltage transport from the extracted graph-of-spaces assembly
to the point assembly, then to the original terminal complex by
contracting each actual connector star. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph Pruning Monoid.CoprodI

variable {V E F : Type} (X : TriComplex V E F)
variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]
variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)
noncomputable section
local instance : DecidableEq (X.TerminalChord A hA) := Classical.decEq _

abbrev TerminalDeckGroup :=
  GAGroup (J := X.TerminalChord A hA) X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot

def terminalAssemblyVoltage (e : Pruning.AssemblyEdge X.terminalE A (J := X.TerminalChord A hA)) :
    X.TerminalDeckGroup A hA :=
  graphVoltage X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot X.terminalRootPaths A e

def pointVoltage (e : X.PointEdge) : X.TerminalDeckGroup A hA :=
  X.terminalAssemblyVoltage A hA ((X.terminalGraphEdgeEquiv A hA).symm e)

theorem pointVoltage_dart (d : Dart X.PointEdge) :
    dartValue (X.pointVoltage A hA) d =
      dartValue (X.terminalAssemblyVoltage A hA) ((X.terminalGraphEdgeEquiv A hA).symm d.1,d.2) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

theorem pointVoltage_face (f : F) :
    wordValue (X.pointVoltage A hA) (X.pointAssembly.faceWord f) = 1 := by
  have h := graphVoltage_face X.terminalV X.terminalE X.terminalF X.terminalBlock
    X.terminalRoot X.terminalRootPaths A (fun j : X.TerminalChord A hA => X.terminalSrc j.1)
    (fun j : X.TerminalChord A hA => X.terminalDst j.1) (X.terminalPorts A hA) (X.terminalFaceEquiv f)
  have he (i : Fin 3) : (X.terminalGraphAssembly A hA).boundary (X.terminalFaceEquiv f) i =
      ((X.terminalGraphEdgeEquiv A hA).symm (X.pointAssembly.boundary f i).1,
        (X.pointAssembly.boundary f i).2) := by
    have hf := X.terminalGraphBoundary A hA (X.terminalFaceEquiv f) i
    rw [Equiv.symm_apply_apply] at hf
    exact Prod.ext (((X.terminalGraphEdgeEquiv A hA).symm_apply_eq.mpr (congrArg Prod.fst hf).symm).symm)
      (congrArg (fun z : Dart X.PointEdge => z.2) hf)
  change dartValue (X.terminalAssemblyVoltage A hA) ((X.terminalGraphAssembly A hA).boundary _ 0) *
    (dartValue (X.terminalAssemblyVoltage A hA) ((X.terminalGraphAssembly A hA).boundary _ 1) *
      (dartValue (X.terminalAssemblyVoltage A hA) ((X.terminalGraphAssembly A hA).boundary _ 2)*1)) = 1 at h
  rw [he 0,he 1,he 2] at h
  exact h

/-- Connector potential for the actual star contraction. Every split
vertex remembers the voltage of the edge from its original vertex. -/
def pointPotential : X.PointVertex → X.TerminalDeckGroup A hA
  | .inl _ => 1
  | .inr n => X.pointVoltage A hA (.inr n)

/-- The original terminal voltage is the true three-edge path voltage
through the point assembly (connector, sheet edge, inverse connector). -/
def terminalVoltage (e : E) : X.TerminalDeckGroup A hA :=
  X.pointPotential A hA (.inr (X.normalEndpoint e false)) *
    X.pointVoltage A hA (.inl e) *
      (X.pointPotential A hA (.inr (X.normalEndpoint e true)))⁻¹

/-- Voltage of an original directed edge, with source and target
potentials of its actual normalized endpoints. -/
theorem terminalVoltage_dart (d : Dart E) :
    dartValue (X.terminalVoltage A hA) d =
      X.pointPotential A hA (.inr (X.normalEndpoint d.1 d.2)) *
        dartValue (X.pointVoltage A hA) (.inl d.1,d.2) *
        (X.pointPotential A hA (.inr (X.normalEndpoint d.1 (!d.2))))⁻¹ := by
  rcases d with ⟨e,b⟩
  cases b
  · rfl
  · simp [terminalVoltage,dartValue,mul_inv_rev,mul_assoc]

theorem terminalVoltage_face (f : F) :
    wordValue (X.terminalVoltage A hA) (X.faceWord f) = 1 := by
  have h := X.pointVoltage_face A hA f
  change dartValue (X.pointVoltage A hA) (X.pointBoundary f 0) *
    (dartValue (X.pointVoltage A hA) (X.pointBoundary f 1) *
      (dartValue (X.pointVoltage A hA) (X.pointBoundary f 2)*1)) = 1 at h
  let Y := X.pointAssembly
  let q := X.pointPotential A hA
  have hval (i : Fin 3) : dartValue (X.terminalVoltage A hA) (X.boundary f i) =
      q (Y.corner f i) * dartValue (X.pointVoltage A hA) (Y.boundary f i) *
        (q (Y.corner f (i+1)))⁻¹ := by
    rw [X.terminalVoltage_dart]
    have he := Y.corner_finish f i
    change .inr (X.normalEndpoint (X.boundary f i).1 (!(X.boundary f i).2)) =
      Y.corner f (i+1) at he
    rw [he]
    rfl
  change dartValue (X.terminalVoltage A hA) (X.boundary f 0) *
    (dartValue (X.terminalVoltage A hA) (X.boundary f 1) *
      (dartValue (X.terminalVoltage A hA) (X.boundary f 2)*1)) = 1
  rw [hval 0,hval 1,hval 2]
  have h0 : (0:Fin 3)+1 = 1 := rfl
  have h1 : (1:Fin 3)+1 = 2 := rfl
  have h2 : (2:Fin 3)+1 = 0 := rfl
  rw [h0,h1,h2]
  simp only [mul_one,mul_assoc,inv_mul_cancel_left]
  change q (Y.corner f 0) * (dartValue (X.pointVoltage A hA) (Y.boundary f 0) *
    (dartValue (X.pointVoltage A hA) (Y.boundary f 1) *
      (dartValue (X.pointVoltage A hA) (Y.boundary f 2) * (q (Y.corner f 0))⁻¹))) = 1
  simp only [mul_one] at h
  change dartValue (X.pointVoltage A hA) (Y.boundary f 0) *
    (dartValue (X.pointVoltage A hA) (Y.boundary f 1) * dartValue (X.pointVoltage A hA) (Y.boundary f 2)) = 1 at h
  rw [← mul_assoc (dartValue (X.pointVoltage A hA) (Y.boundary f 1)),
    ← mul_assoc (dartValue (X.pointVoltage A hA) (Y.boundary f 0)),h]
  simp

#print axioms terminalVoltage_face
end
end RandomThresholds.TriComplex
