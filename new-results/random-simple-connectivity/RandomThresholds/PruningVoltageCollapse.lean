import RandomThresholds.PruningCoverMetricShortcuts
import RandomThresholds.TopologyCollapse

/-! Genuine free-pair collapse in the voltage cover: the same lifted
vertices are retained, every kept lifted edge is unchanged, and each
removed lifted edge is replaced by an actual two-edge surviving route.
No abstract inverse-shortcut condition is assumed. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open SimpleGraph

variable {V E F G : Type*} [Group G]
variable {X : TriComplex V E F} (p : X.FreePair) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

def FreePair.keptVoltage (e : p.EKeep) : G := φ e.1

include hφ in
theorem FreePair.keptVoltage_face (f : p.FKeep) :
    wordValue (p.keptVoltage φ) (p.collapse.faceWord f) = 1 := hφ f.1

/-- Actual voltage covers before and after the free-pair deletion. -/
abbrev FreePair.newCover := p.collapse.voltageCover (p.keptVoltage φ) (p.keptVoltage_face φ hφ)

theorem FreePair.keep_endpoint (g : G) (e : p.EKeep) (b : Bool) :
    (p.newCover φ hφ).endpoint (g,e) b = (X.voltageCover φ hφ).endpoint (g,e.1) b := rfl

theorem FreePair.newCover_graph_le : (p.newCover φ hφ).dartGraph ≤ (X.voltageCover φ hφ).dartGraph := by
  intro x y h
  obtain ⟨⟨⟨g,e⟩,b⟩,h₁,h₂⟩ := h
  exact ⟨((g,e.1),b),h₁,h₂⟩

theorem FreePair.kept_lift_adj (d : Dart (G × E)) (hd : d.1.2 ≠ p.removedEdge) :
    (p.newCover φ hφ).dartGraph.Adj ((X.voltageCover φ hφ).start d) ((X.voltageCover φ hφ).finish d) :=
  ⟨((d.1.1,⟨d.1.2,hd⟩),d.2),rfl,rfl⟩

theorem FreePair.other_lifted_side (g : G) (i : Fin 3) (hi : i ≠ p.side) :
    (((X.voltageCover φ hφ).boundary (g,p.face) i).1.2) ≠ p.removedEdge :=
  p.side_ne_removed i hi

/-- The two opposite sides of the actual lifted triangle give a two-step
path around the removed oriented side. -/
theorem FreePair.lifted_face_shortcut (g : G) :
    ∃ z, (p.newCover φ hφ).dartGraph.Adj
      ((X.voltageCover φ hφ).start ((X.voltageCover φ hφ).boundary (g,p.face) p.side)) z ∧
      (p.newCover φ hφ).dartGraph.Adj z
      ((X.voltageCover φ hφ).finish ((X.voltageCover φ hφ).boundary (g,p.face) p.side)) := by
  let Y := X.voltageCover φ hφ
  let d := Y.boundary (g,p.face) p.side
  let e := Y.boundary (g,p.face) (p.side+1)
  let k := Y.boundary (g,p.face) ((p.side+1)+1)
  have h₁ : Y.finish d = Y.start e := Y.finish_boundary_cycle (g,p.face) p.side
  have h₂ : Y.finish e = Y.start k := Y.finish_boundary_cycle (g,p.face) (p.side+1)
  have h₃ : Y.finish k = Y.start d := by
    change Y.finish (Y.boundary (g,p.face) ((p.side+1)+1)) = _
    rw [Y.finish_boundary_cycle,p.nextnextnext]
  have he := p.kept_lift_adj φ hφ e (p.other_lifted_side φ hφ g (p.side+1) p.next_ne)
  have hk := p.kept_lift_adj φ hφ k (p.other_lifted_side φ hφ g ((p.side+1)+1) p.nextnext_ne)
  exact ⟨Y.finish e,by rw [h₂,← h₃]; exact hk.symm,by rw [h₁]; exact he.symm⟩

/-- Every actual old lifted edge is retained or can be replaced by
two actual surviving edges with the same lifted endpoints. -/
theorem FreePair.cover_inverse_shortcut {x y : G × V} (hxy : (X.voltageCover φ hφ).dartGraph.Adj x y) :
    (p.newCover φ hφ).dartGraph.Adj x y ∨
      ∃ z, (p.newCover φ hφ).dartGraph.Adj x z ∧ (p.newCover φ hφ).dartGraph.Adj z y := by
  obtain ⟨d,rfl,rfl⟩ := hxy
  by_cases hd : d.1.2 ≠ p.removedEdge
  · exact Or.inl (p.kept_lift_adj φ hφ d hd)
  · right
    have he : d.1.2 = (X.boundary p.face p.side).1 := not_ne_iff.mp hd
    obtain ⟨g,hg,_⟩ := X.face_lift_unique_side φ hφ p.face p.side d.1.1
    let q := (X.voltageCover φ hφ).boundary (g,p.face) p.side
    have hq : d.1 = q.1 := by
      change _ = ((X.voltageCover φ hφ).boundary (g,p.face) p.side).1
      rw [hg]
      exact Prod.ext rfl he
    have H := p.lifted_face_shortcut φ hφ g
    by_cases hb : d.2 = q.2
    · have hh : d = q := Prod.ext hq hb
      rwa [hh]
    · have hb' : d.2 = !q.2 := by cases hb₁ : d.2 <;> cases hb₂ : q.2 <;> simp_all
      have hh : d = q.rev := Prod.ext hq hb'
      rw [hh,(X.voltageCover φ hφ).start_rev,(X.voltageCover φ hφ).finish_rev]
      obtain ⟨z,hxz,hzy⟩ := H
      exact ⟨z,hzy.symm,hxz.symm⟩

#print axioms FreePair.newCover_graph_le
#print axioms FreePair.cover_inverse_shortcut

end RandomThresholds.TriComplex
