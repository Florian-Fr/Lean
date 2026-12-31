import RandomThresholds.PruningTerminalSelective

/-! The actual universal cover of a closed rationally H2-free terminal
state has small tree interval coverage under precise selective density
and a bound on normalized pure component size. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]
variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)
noncomputable section
local instance : DecidableEq (X.TerminalChord A hA) := Classical.decEq _

theorem terminal_selective_cover_metric (hTree : A.IsTree)
    (flag : Bool) (hd : X.SelectiveDensity flag)
    (hfree : (X.boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, X.degree e ≠ 1)
    (M : ℕ) (hM : 2 ≤ M)
    (hv : ∀ c : X.normalize.GraphComponent, Nonempty (X.normalize.ComponentF c) →
      Nat.card (X.normalize.ComponentV c) ≤ M) :
    ∃ T : SimpleGraph (X.TerminalDeckGroup A hA × V), ∃ hT : T.IsTree,
      T ≤ (X.terminalCover A hA).dartGraph ∧
      CoversIntervals hT id id (X.terminalCover A hA).dartGraph (2*M) := by
  classical
  apply X.terminal_classified_cover_metric A hA hTree M hM _ hv
  intro c hf
  have : Finite X.NormalVertex := Finite.of_surjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
  let : Fintype (X.normalize.ComponentE c) := Fintype.ofFinite _
  let : Fintype (X.normalize.ComponentF c) := Fintype.ofFinite _
  let : Fintype (X.normalize.ComponentV c) := Fintype.ofFinite _
  exact X.normComponent_selective_classification c hf flag hd hfree hclosed

/-- Actual terminal lifted graph thin-geodesic-triangle bound. No
abstract hypothesis on the local loop groups remains. -/
theorem terminal_selective_cover_thin (hTree : A.IsTree)
    (flag : Bool) (hd : X.SelectiveDensity flag)
    (hfree : (X.boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, X.degree e ≠ 1)
    (M : ℕ) (hM : 2 ≤ M)
    (hv : ∀ c : X.normalize.GraphComponent, Nonempty (X.normalize.ComponentF c) →
      Nat.card (X.normalize.ComponentV c) ≤ M)
    {x y z : X.TerminalDeckGroup A hA × V}
    (q : (X.terminalCover A hA).dartGraph.Walk x y)
    (hq : q.length = (X.terminalCover A hA).dartGraph.dist x y)
    (r : (X.terminalCover A hA).dartGraph.Walk x z)
    (t : (X.terminalCover A hA).dartGraph.Walk z y)
    {b : X.TerminalDeckGroup A hA × V} (hb : b ∈ q.support) :
    ∃ c, (c ∈ r.support ∨ c ∈ t.support) ∧ (X.terminalCover A hA).dartGraph.dist b c ≤ 6*M := by
  obtain ⟨T,hT,hle,hcov⟩ := X.terminal_selective_cover_metric A hA hTree flag hd hfree hclosed M hM hv
  have hconn := hT.connected.mono hle
  obtain ⟨c,hc,h⟩ := shortcut_thin_triangle hT id id _ hconn (fun _ => rfl) hcov q hq r t hb
  exact ⟨c,hc,by omega⟩

#print axioms terminal_selective_cover_metric
#print axioms terminal_selective_cover_thin
end
end RandomThresholds.TriComplex
