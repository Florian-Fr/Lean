module

public import NeuralCodes.DiskTest
public import NeuralCodes.NetworkTable
public import NeuralCodes.FacePrinter

/-!
# The face query for the formula complex

Search for a variable complex or a gate disk containing the four given columns.
Every gate can be named by a kind and an input position. The final gate uses
the same name at every position.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT

private theorem covered_iff (w : List Bool) (Q : Finset ℕ) :
    Covered (complexAt w) Q ↔
      (∃ i : Pos w, Covered (bBall (w.length + 1) i) Q) ∨
      ∃ (g : Kind) (i : Pos w),
        Covered (Routed.gDisk uniformRoute (padFormula w) (gate g i)) Q := by
  constructor
  · rintro ⟨σ, hs, hsub⟩
    rcases (Routed.mem_network uniformRoute (padFormula w)).mp hs with ⟨i, hi⟩ | ⟨g, hg⟩
    · exact Or.inl ⟨i, σ, hi, hsub⟩
    right
    cases g with
    | lit i b => exact ⟨.lit b, i, σ, hg, hsub⟩
    | orGate j f => exact ⟨.disj f, j, σ, hg, hsub⟩
    | finish => exact ⟨.stop, 0, σ, hg, hsub⟩
  rintro (⟨i, σ, hs, hsub⟩ | ⟨g, i, σ, hs, hsub⟩)
  · exact ⟨σ, Routed.ball_le_network uniformRoute (padFormula w) i hs, hsub⟩
  · exact ⟨σ, Routed.disk_le_network uniformRoute (padFormula w) (gate g i) hs, hsub⟩

/-- Search the entire assembly for a face containing the four columns. -/
theorem Four.network_test {X : Type} {C : Ctx X} {q : X → Finset ℕ} (hq : Four C q) :
    Test C (fun x => Covered (complexAt (C.word x)) (q x)) := by
  simp only [covered_iff]
  refine Test.disj (Test.position ?_) (Test.existsFinite fun g => Test.position ?_)
  · exact hq.push.variable_test (pushAt C)
  · exact hq.push.gate_test (pushAt C) g

/-- Membership of a quadruple is a polynomial time cursor test. -/
theorem query_test : QuadTest width 2 query := by
  intro X C i j k l hi hj hk hl
  exact Four.network_test (q := fun x => {i x, j x, k x, l x})
    ⟨i, j, k, l, hi, hj, hk, hl, fun _ => rfl⟩

/-- Emit all nonempty faces of the numbered complex. -/
noncomputable def faceOutput (w : List Bool) : Tape := quadTable (span width 2 w) (query w)

/-- The time bound includes finding the faces and writing all columns of each row. -/
theorem faceOutput_polyTime :
    ∃ M : Turing.TM2ComputableInPolyTime id id faceOutput, ∀ k, Finite (M.tm.Γ k) :=
  quadTable_polyTime _ _ _ query_test

theorem faceOutput_encodes (w : List Bool) [DecidablePred (· ∈ tableComplex w)] :
    Encodes (faceSet (tableComplex w)) (faceOutput w) :=
  quadTable_encodes _ (tableComplex_ne_bot w) (tableComplex_dim w) _ (query_iff w)

end NeuralCodes.Cook
