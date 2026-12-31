import RandomThresholds.PruningTerminalGraphQuotient

/-! Actual terminal universal cover admits the quantified spanning-tree
interval bound via genuine connector stars and finite normalized blocks. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)
variable [LinearOrder V] [LinearOrder X.normalize.GraphComponent]
variable (A : SimpleGraph X.TerminalIndex) (hA : A ≤ X.terminalIncidence)
noncomputable section
local instance : DecidableEq (X.TerminalChord A hA) := Classical.decEq _

abbrev terminalCoset := graphComponent (J := X.TerminalChord A hA) X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot

/-- Actual lifted connector edge reaches its star center from any
noncentral normalized vertex; it connects distinct developed cosets. -/
theorem terminalProjection_leg (b : X.TerminalLiftedAssembly A hA) :
    let r := X.terminalCenter A hA (X.terminalLiftedProjection A hA b)
    r = b ∨ ((X.terminalLiftedGraphCover A hA).dartGraph.Adj r b ∧
      X.terminalCoset A hA r ≠ X.terminalCoset A hA b) := by
  dsimp only
  rcases b with ⟨g,v⟩
  obtain ⟨u,rfl⟩ := X.terminalVertexEquiv.surjective v
  cases u with
  | inl a =>
    left
    change (g * (X.pointPotential A hA (X.terminalVertexEquiv.symm (X.terminalVertexEquiv (.inl a))))⁻¹,_) = _
    simp [terminalLiftedProjection,pointPotential,pointProjection]
  | inr n =>
    right
    let k := (X.terminalConnectorEquiv A hA).symm n
    let t := g * (X.pointVoltage A hA (.inr n))⁻¹
    have he : X.terminalGraphEdgeEquiv A hA (.inr k) = .inr n :=
      congrArg Sum.inr ((X.terminalConnectorEquiv A hA).apply_symm_apply n)
    have hsrc : (X.terminalLiftedGraphCover A hA).endpoint (t,.inr k) false =
        (t,X.terminalVertexEquiv (.inl (X.normalProjection n))) := by
      apply (Equiv.prodCongr (Equiv.refl _) X.terminalVertexEquiv.symm).injective
      change Prod.map id X.terminalVertexEquiv.symm ((X.terminalLiftedGraphCover A hA).endpoint (t,.inr k) false) = _
      rw [X.terminalLifted_endpoint,he]
      change (t,.inl (X.normalProjection n)) = (t,X.terminalVertexEquiv.symm (X.terminalVertexEquiv _))
      rw [Equiv.symm_apply_apply]
    have hdst : (X.terminalLiftedGraphCover A hA).endpoint (t,.inr k) true =
        (g,X.terminalVertexEquiv (.inr n)) := by
      apply (Equiv.prodCongr (Equiv.refl _) X.terminalVertexEquiv.symm).injective
      change Prod.map id X.terminalVertexEquiv.symm ((X.terminalLiftedGraphCover A hA).endpoint (t,.inr k) true) = _
      rw [X.terminalLifted_endpoint,he]
      change (t * X.pointVoltage A hA (.inr n),.inr n) =
        (g,X.terminalVertexEquiv.symm (X.terminalVertexEquiv _))
      rw [Equiv.symm_apply_apply]
      simp [t,mul_assoc]
    have hr : X.terminalCenter A hA (X.terminalLiftedProjection A hA
        (g,X.terminalVertexEquiv (.inr n))) = (t,X.terminalVertexEquiv (.inl (X.normalProjection n))) := by
      simp [terminalCenter,terminalLiftedProjection,pointPotential,pointProjection,t]
    rw [hr,← hsrc,← hdst]
    exact ⟨(X.terminalLiftedGraphCover A hA).dart_adj ((t,.inr k),false),
      (graphComponent_connector_iff X.terminalV X.terminalE X.terminalF X.terminalBlock
        X.terminalRoot X.terminalRootPaths A (fun j : X.TerminalChord A hA => X.terminalSrc j.1)
        (fun j : X.TerminalChord A hA => X.terminalDst j.1) (X.terminalPorts A hA) t (.inr k)).mpr
        ⟨k,rfl⟩⟩

/-- A two-leg star furnishes the exact required crossing-only cluster
walk. No dependence on the center choice obscures the actual vertices. -/
theorem shortStarWalk {U C D : Type*} (G : SimpleGraph U) (π : U → C) (φ : U → D)
    (b c r : U) (h : π b = π c) (hr : π r = π b)
    (hb : r = b ∨ (G.Adj r b ∧ φ r ≠ φ b))
    (hc : r = c ∨ (G.Adj r c ∧ φ r ≠ φ c)) :
    ∃ q : G.Walk b c, (∀ z ∈ q.support, π z = π b) ∧
      ∀ e ∈ q.edges, ∃ u v, e = s(u,v) ∧ φ u ≠ φ v := by
  rcases hb with rfl|⟨hb,hb'⟩
  · rcases hc with rfl|⟨hc,hc'⟩
    · exact ⟨SimpleGraph.Walk.nil,by simp,by simp⟩
    · refine ⟨SimpleGraph.Walk.cons hc SimpleGraph.Walk.nil,?_,?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl
        · rfl
        · exact h.symm
      · intro e he
        simp only [SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,List.mem_singleton] at he
        exact ⟨_,_,he,hc'⟩
  · rcases hc with rfl|⟨hc,hc'⟩
    · refine ⟨SimpleGraph.Walk.cons hb.symm SimpleGraph.Walk.nil,?_,?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl
        · rfl
        · exact hr
      · intro e he
        simp only [SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,List.mem_singleton] at he
        exact ⟨_,_,he,hb'.symm⟩
    · refine ⟨SimpleGraph.Walk.cons hb.symm (SimpleGraph.Walk.cons hc SimpleGraph.Walk.nil),?_,?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl
        · rfl
        · exact hr
        · exact h.symm
      · intro e he
        simp only [SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with he|he
        · exact ⟨_,_,he,hb'.symm⟩
        · exact ⟨_,_,he,hc'⟩

/-- Exact connected star fibers consisting entirely of actual
intercoset connectors. -/
theorem terminalProjection_cluster (b c : X.TerminalLiftedAssembly A hA)
    (h : X.terminalLiftedProjection A hA b = X.terminalLiftedProjection A hA c) :
    ∃ q : (X.terminalLiftedGraphCover A hA).dartGraph.Walk b c,
      (∀ z ∈ q.support, X.terminalLiftedProjection A hA z = X.terminalLiftedProjection A hA b) ∧
      ∀ e ∈ q.edges, ∃ u v, e = s(u,v) ∧
        X.terminalCoset A hA u ≠ X.terminalCoset A hA v := by
  have hb := X.terminalProjection_leg A hA b
  have hc := X.terminalProjection_leg A hA c
  let r := X.terminalCenter A hA (X.terminalLiftedProjection A hA b)
  have hr : X.terminalLiftedProjection A hA r = X.terminalLiftedProjection A hA b :=
    X.terminalProjection_center A hA _
  change r = b ∨ _ at hb
  rw [← h] at hc
  exact shortStarWalk _ _ _ b c r h hr hb hc

/-- Actual original terminal universal-cover metric, with all star
contractions justified. The remaining hypothesis is exactly the size
and finite group bound for each normalized layer. -/
theorem terminal_cover_metric
    [∀ i, Finite (X.terminalV i)]
    [∀ i, Finite (blockGroup X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot i)]
    (hTree : A.IsTree) (K : ℕ)
    (hK : ∀ i, Nat.card (blockGroup X.terminalV X.terminalE X.terminalF X.terminalBlock X.terminalRoot i) *
      Nat.card (X.terminalV i) ≤ K+1) :
    ∃ T : SimpleGraph (X.TerminalDeckGroup A hA × V), ∃ hT : T.IsTree,
      T ≤ (X.terminalCover A hA).dartGraph ∧
      CoversIntervals hT id id (X.terminalCover A hA).dartGraph K := by
  let Xv := X.terminalV
  let Xe := X.terminalE
  let Xf := X.terminalF
  let Xb := X.terminalBlock
  let Xa := X.terminalRoot
  let Xp := X.terminalRootPaths
  let s := fun j : X.TerminalChord A hA => X.terminalSrc j.1
  let t := fun j : X.TerminalChord A hA => X.terminalDst j.1
  let P := X.terminalPorts A hA
  let (c : VertexCoset (J := X.TerminalChord A hA) (blockGroup Xv Xe Xf Xb Xa)) :
      Finite (Fiber (X.terminalCoset A hA) c) := developedFiber_finite Xv Xe Xf Xb Xa c
  have H := terminal_connector_contraction_coverage (X.terminalLiftedProjection A hA)
    (X.terminalCoset A hA) (incidenceDevelopment_isTree _ A s t hTree)
    (graph_cover_simple_connected Xv Xe Xf Xb Xa Xp A s t P hTree)
    (graph_fiber_connected_actual Xv Xe Xf Xb Xa Xp A s t P)
    (fun {_ _} he hn => graph_cover_cross Xv Xe Xf Xb Xa Xp A s t P he hn)
    (fun {_ _ _ _} he hf hn hs ht => graph_cover_cross_unique Xv Xe Xf Xb Xa Xp A s t P hTree he hf hn hs ht)
    K (fun c => by
      change Nat.card (DevelopedFiber Xv Xe Xf Xb Xa c) ≤ K+1
      rw [developedFiber_card]
      exact hK c.1)
    (X.terminalProjection_surj A hA) (X.terminalProjection_cluster A hA)
  change ∃ T : SimpleGraph _, ∃ hT : T.IsTree,
    T ≤ quotientGraph (X.terminalLiftedProjection A hA) (X.terminalLiftedGraphCover A hA).dartGraph ∧
    CoversIntervals hT id id (quotientGraph (X.terminalLiftedProjection A hA)
      (X.terminalLiftedGraphCover A hA).dartGraph) K at H
  rwa [X.terminalCover_graph_quotient] at H

#print axioms terminalProjection_cluster
#print axioms terminal_cover_metric
end
end RandomThresholds.TriComplex
