import RandomThresholds.PruningActualHistory

/-! Assemble the actual terminal selective classification, real universal
cover, and genuine finite mixed pruning history into a single bound
for the original graph of the faithfully lifted state. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [Fintype V] [LinearOrder V]
variable (X : TriComplex V E F) {S T : FaceState X.incident} {d : ℕ}
variable [LinearOrder (stateComplex X T).normalize.GraphComponent]
variable (A : SimpleGraph (stateComplex X T).TerminalIndex)
variable (hA : A ≤ (stateComplex X T).terminalIncidence)
noncomputable section
local instance : DecidableEq ((stateComplex X T).TerminalChord A hA) := Classical.decEq _
local instance : DecidableEq ((stateComplex X T).TerminalDeckGroup A hA) := Classical.decEq _

def terminalStateVoltage (hTree : A.IsTree) :
    StateVoltage (G := (stateComplex X T).TerminalDeckGroup A hA) X T where
  val := (stateComplex X T).terminalVoltage A hA
  faces := (stateComplex X T).terminalVoltage_face A hA
  faithful b := by
    have he := funext ((stateComplex X T).terminalWordGroupEquiv_apply A hA hTree b)
    rw [← he]
    exact ((stateComplex X T).terminalWordGroupEquiv A hA hTree b).bijective

theorem StateHistory.selective_metric (H : StateHistory X S T d)
    (hTree : A.IsTree) (flag : Bool) (hd : (stateComplex X T).SelectiveDensity flag)
    (hfree : ((stateComplex X T).boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, (stateComplex X T).degree e ≠ 1)
    (M : ℕ) (hM : 2 ≤ M)
    (hv : ∀ c : (stateComplex X T).normalize.GraphComponent,
      Nonempty ((stateComplex X T).normalize.ComponentF c) →
      Nat.card ((stateComplex X T).normalize.ComponentV c) ≤ M) :
    ∃ φ : StateVoltage (G := (stateComplex X T).TerminalDeckGroup A hA) X S,
      ∃ B : SimpleGraph ((stateComplex X T).TerminalDeckGroup A hA × V), ∃ hB : B.IsTree,
        B ≤ φ.graph X ∧ CoversIntervals hB id id (φ.graph X) (2*M+d) := by
  obtain ⟨B,hB,hle,hcov⟩ := (stateComplex X T).terminal_selective_cover_metric A hA hTree flag hd hfree hclosed M hM hv
  let ψ := terminalStateVoltage X A hA hTree
  obtain ⟨φ,hφ,hc⟩ := H.extend_metric X ψ B hB hle (2*M) hcov
  exact ⟨φ,B,hB,hφ,hc⟩

theorem StateHistory.selective_thin (H : StateHistory X S T d)
    (hTree : A.IsTree) (flag : Bool) (hd : (stateComplex X T).SelectiveDensity flag)
    (hfree : ((stateComplex X T).boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, (stateComplex X T).degree e ≠ 1)
    (M : ℕ) (hM : 2 ≤ M)
    (hv : ∀ c : (stateComplex X T).normalize.GraphComponent,
      Nonempty ((stateComplex X T).normalize.ComponentF c) →
      Nat.card ((stateComplex X T).normalize.ComponentV c) ≤ M) :
    ∃ φ : StateVoltage (G := (stateComplex X T).TerminalDeckGroup A hA) X S,
      ∀ {x y z : (stateComplex X T).TerminalDeckGroup A hA × V}
        (p : (φ.graph X).Walk x y), p.length = (φ.graph X).dist x y →
        ∀ (q : (φ.graph X).Walk x z) (r : (φ.graph X).Walk z y) {a},
          a ∈ p.support → ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧
            (φ.graph X).dist a b ≤ 3*(2*M+d) := by
  obtain ⟨φ,B,hB,hle,hcov⟩ := H.selective_metric X A hA hTree flag hd hfree hclosed M hM hv
  refine ⟨φ,?_⟩
  intro x y z p hp q r a ha
  exact shortcut_thin_triangle hB id id _ (hB.connected.mono hle) (fun _ => rfl) hcov p hp q r ha

#print axioms StateHistory.selective_metric
#print axioms StateHistory.selective_thin
end
end RandomThresholds.Pruning
