import RandomThresholds.PruningTerminalUniversal

/-! Actual quotient of the graph-of-spaces lifted 1-skeleton by its
connector stars is the original terminal universal-cover 1-skeleton.
Coordinates are corrected by the genuine connector voltages. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)
variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]
variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)
noncomputable section
local instance : DecidableEq (X.TerminalChord A hA) := Classical.decEq _

abbrev TerminalLiftedAssembly := X.TerminalDeckGroup A hA × Sigma X.terminalV
abbrev TerminalAssemblyEdge := Pruning.AssemblyEdge X.terminalE A (J := X.TerminalChord A hA)

def terminalLiftedGraphCover := graphAssemblyCover X.terminalV X.terminalE X.terminalF
  X.terminalBlock X.terminalRoot X.terminalRootPaths A
  (fun j : X.TerminalChord A hA => X.terminalSrc j.1)
  (fun j : X.TerminalChord A hA => X.terminalDst j.1) (X.terminalPorts A hA)

def terminalLiftedProjection (b : X.TerminalLiftedAssembly A hA) :
    X.TerminalDeckGroup A hA × V :=
  let v := X.terminalVertexEquiv.symm b.2
  (b.1 * (X.pointPotential A hA v)⁻¹,X.pointProjection v)

def terminalCenter (b : X.TerminalDeckGroup A hA × V) :
    X.TerminalLiftedAssembly A hA := (b.1,X.terminalVertexEquiv (.inl b.2))

@[simp] theorem terminalProjection_center (b : X.TerminalDeckGroup A hA × V) :
    X.terminalLiftedProjection A hA (X.terminalCenter A hA b) = b := by
  rcases b with ⟨g,v⟩
  simp [terminalLiftedProjection,terminalCenter,pointPotential,pointProjection]

theorem terminalProjection_surj : Function.Surjective (X.terminalLiftedProjection A hA) :=
  fun b => ⟨X.terminalCenter A hA b,X.terminalProjection_center A hA b⟩

/-- Relabeled lifted graph endpoints agree with the actual point
assembly voltage endpoints. -/
theorem terminalLifted_endpoint (g : X.TerminalDeckGroup A hA)
    (e : X.TerminalAssemblyEdge A hA) (b : Bool) :
    Prod.map id X.terminalVertexEquiv.symm ((X.terminalLiftedGraphCover A hA).endpoint (g,e) b) =
      (X.pointAssembly.voltageCover (X.pointVoltage A hA) (X.pointVoltage_face A hA)).endpoint
        (g,X.terminalGraphEdgeEquiv A hA e) b := by
  apply Prod.ext
  · cases b
    · rfl
    · change g * X.terminalAssemblyVoltage A hA e =
        g * X.pointVoltage A hA (X.terminalGraphEdgeEquiv A hA e)
      unfold pointVoltage
      rw [Equiv.symm_apply_apply]
  · exact X.terminalGraphEndpoint A hA e b

/-- Projection at either endpoint is precisely the gauged point
assembly endpoint formula, with genuine original vertex projection. -/
theorem terminalProjection_endpoint (g : X.TerminalDeckGroup A hA)
    (e : X.TerminalAssemblyEdge A hA) (b : Bool) :
    X.terminalLiftedProjection A hA ((X.terminalLiftedGraphCover A hA).endpoint (g,e) b) =
      let v := X.pointAssembly.endpoint (X.terminalGraphEdgeEquiv A hA e) b
      ((if b then g * X.pointVoltage A hA (X.terminalGraphEdgeEquiv A hA e) else g) *
          (X.pointPotential A hA v)⁻¹,X.pointProjection v) := by
  have h := X.terminalLifted_endpoint A hA g e b
  change X.terminalLiftedProjection A hA _ = _
  unfold terminalLiftedProjection
  rw [show X.terminalVertexEquiv.symm ((X.terminalLiftedGraphCover A hA).endpoint (g,e) b).2 =
    X.pointAssembly.endpoint (X.terminalGraphEdgeEquiv A hA e) b from congrArg Prod.snd h]
  have hg := congrArg Prod.fst h
  exact Prod.ext (congrArg (fun z => z * (X.pointPotential A hA
    (X.pointAssembly.endpoint (X.terminalGraphEdgeEquiv A hA e) b))⁻¹) hg) rfl

/-- Every connector edge has both lifted endpoints in one actual
contracted star. -/
theorem terminalConnector_projection (g : X.TerminalDeckGroup A hA)
    (k : Pruning.BaseTreeEdge A ⊕ X.TerminalChord A hA) :
    X.terminalLiftedProjection A hA ((X.terminalLiftedGraphCover A hA).endpoint (g,.inr k) false) =
      X.terminalLiftedProjection A hA ((X.terminalLiftedGraphCover A hA).endpoint (g,.inr k) true) := by
  rw [X.terminalProjection_endpoint,X.terminalProjection_endpoint]
  change (g * (X.pointPotential A hA (.inl _))⁻¹,_) =
    (g * X.pointVoltage A hA (.inr _) * (X.pointPotential A hA (.inr _))⁻¹,_)
  simp [pointPotential,mul_assoc]
  rfl

/-- A genuine sheet edge is mapped to the exact original lifted edge,
with source coordinate shifted by the source connector potential. -/
theorem terminalSheet_projection (g : X.TerminalDeckGroup A hA) (e : E) (b : Bool) :
    X.terminalLiftedProjection A hA ((X.terminalLiftedGraphCover A hA).endpoint
      (g,.inl (X.terminalEdgeEquiv e)) b) =
    (X.terminalCover A hA).endpoint
      (g * (X.pointPotential A hA (.inr (X.normalEndpoint e false)))⁻¹,e) b := by
  rw [X.terminalProjection_endpoint]
  have he : X.terminalGraphEdgeEquiv A hA (.inl (X.terminalEdgeEquiv e)) = (.inl e) :=
    congrArg Sum.inl (X.terminalEdgeEquiv.symm_apply_apply e)
  rw [he]
  cases b
  · rfl
  · change (g * X.pointVoltage A hA (.inl e) *
      (X.pointPotential A hA (.inr (X.normalEndpoint e true)))⁻¹,_) =
      ((g * (X.pointPotential A hA (.inr (X.normalEndpoint e false)))⁻¹) *
        X.terminalVoltage A hA e,_)
    simp [terminalVoltage,mul_assoc]
    rfl

/-- Exact quotient graph, neither missing edges nor spurious ones
introduced by the connector contraction. -/
theorem terminalCover_graph_quotient :
    quotientGraph (X.terminalLiftedProjection A hA) (X.terminalLiftedGraphCover A hA).dartGraph =
      (X.terminalCover A hA).dartGraph := by
  ext x y
  constructor
  · rintro ⟨hn,u,v,hu,hv,⟨⟨⟨g,e⟩,b⟩,hs,ht⟩⟩
    subst u; subst v; subst x; subst y
    rcases e with e|k
    · obtain ⟨e,rfl⟩ := X.terminalEdgeEquiv.surjective e
      refine ⟨((g * (X.pointPotential A hA (.inr (X.normalEndpoint e false)))⁻¹,e),b),?_,?_⟩
      · exact (X.terminalSheet_projection A hA g e b).symm
      · exact (X.terminalSheet_projection A hA g e (!b)).symm
    · exfalso
      apply hn
      cases b
      · exact X.terminalConnector_projection A hA g k
      · exact (X.terminalConnector_projection A hA g k).symm
  · rintro ⟨⟨⟨g,e⟩,b⟩,rfl,rfl⟩
    let t := g * X.pointPotential A hA (.inr (X.normalEndpoint e false))
    have ht : t * (X.pointPotential A hA (.inr (X.normalEndpoint e false)))⁻¹ = g := by
      simp [t,mul_assoc]
    have hs := X.terminalSheet_projection A hA t e b
    have hf := X.terminalSheet_projection A hA t e (!b)
    rw [ht] at hs hf
    exact ⟨(X.terminalCover A hA).start_ne_finish _,
      _,_,hs,hf,(X.terminalLiftedGraphCover A hA).dart_adj ((t,.inl (X.terminalEdgeEquiv e)),b)⟩

#print axioms terminalCover_graph_quotient
end
end RandomThresholds.TriComplex
