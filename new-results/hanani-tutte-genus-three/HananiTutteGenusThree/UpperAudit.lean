import HananiTutteGenusThree.UpperMain
import HananiTutteGenusThree.UpperGadgetParity

/-!
# Audit of the upper-bound formalization

Statement pins (each main theorem restated verbatim and proved by the original name), pins of
the definitions entering the statements, and `#print axioms` guards.
-/

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon HananiTutteGenusThree.Upper
open HananiTutteGenusThree.Planarization
open TopComb.Nerve TopComb.TriangulatedSurfaces Set

/-! ## Definitions entering the statements -/

example (e f : KEdge) : KIndependent e f ↔
    ((ends e).1≠(ends f).1 ∧ (ends e).1≠(ends f).2 ∧ (ends e).2≠(ends f).1 ∧
      (ends e).2≠(ends f).2) := Iff.rfl

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IndependentlyEven ↔
    ∀ e f, KIndependent e f →
      (range (Dr.arc e) ∩ range (Dr.arc f)).Finite ∧
        (range (Dr.arc e) ∩ range (Dr.arc f)).ncard % 2 = 0 := Iff.rfl

example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) : Dr.IsEmbedding ↔
    ∀ e f, e≠f → range (Dr.arc e) ∩ range (Dr.arc f) =
      Dr.site '' {v | (v=(ends e).1 ∨ v=(ends e).2) ∧ (v=(ends f).1 ∨ v=(ends f).2)} := Iff.rfl

/-- The fields of a drawing: injective vertex points, closed embedded unit-interval arcs from
the first to the second endpoint of each edge, meeting no other vertex point. -/
example (X : Type) [TopologicalSpace X] (Dr : KDrawing X) :
    Function.Injective Dr.site ∧ (∀ e, Topology.IsClosedEmbedding (Dr.arc e)) ∧
    (∀ e, Dr.arc e 0 = Dr.site (ends e).1) ∧ (∀ e, Dr.arc e 1 = Dr.site (ends e).2) ∧
    (∀ e v t, Dr.arc e t = Dr.site v → v=(ends e).1 ∨ v=(ends e).2) :=
  ⟨Dr.site_injective,Dr.arc_embedding,Dr.arc_zero,Dr.arc_one,Dr.arc_vertex⟩

/-- `kRotation` is a rotation system of `K` itself: its darts, tails, reversal and edges are
those of `K`. -/
example : (∀ d, kRotation.ribbon.vertex d = tail d) ∧ (∀ d, kRotation.ribbon.rev d = rev d) ∧
    (∀ d, kRotation.ribbon.edge d = d.1) :=
  ⟨kRotation.vertex_eq,kRotation.rev_eq,kRotation.edge_eq⟩

/-! ## Statement pins -/

theorem pinKRotation :
    kRotation.ribbon.surface.eulerChar = -6 ∧
    Nonempty (Poly kRotation.ribbon.surface ≃ₜ WordSpace (SurfaceType.orientable 4).word) ∧
    Topology.IsClosedEmbedding kRotation.ribbon.graphInclusion :=
  kRotation_genus_four

theorem pinEmbedding :
    ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 4).word), Dr.IsEmbedding :=
  K_embedding_genus_four

theorem pinDrawing :
    ∃ Dr : KDrawing (WordSpace (SurfaceType.orientable 3).word), Dr.IndependentlyEven :=
  K_independentlyEven_genus_three

theorem pinGadgetSurface :
    Nonempty (Poly (gluedRibbon gadgetData).surface ≃ₜ
      WordSpace (SurfaceType.orientable 3).word) :=
  gadgetSurface_genus_three

theorem pinGluedExact {m k nf : Nat} (I : InnerData m k nf) :
    ∃ g : Nat, 2 - 2*(g:Int) = (k:Int) + nf - m ∧
      Nonempty (Poly (gluedRibbon I).surface ≃ₜ WordSpace (SurfaceType.orientable g).word) :=
  glued_surface_exact I

theorem pinEvenAway (c c' : Fin 12)
    (hc : (ag originalEdges c.val).1≠(ag originalEdges c'.val).1) :
    ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).Finite ∧
      ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).ncard % 2 = 0 :=
  even_away_from_terminals c c' hc

theorem pinPathParity : ∀ s t : Fin 12, s.val/4≠t.val/4 →
    ((tailList s.val).toFinset ∩ (tailList t.val).toFinset).card % 2 = 0 :=
  pathParity

/-! ## Axioms -/

/-- info: 'pinKRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinKRotation

/-- info: 'pinEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinEmbedding

/-- info: 'pinDrawing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinDrawing

/-- info: 'pinGadgetSurface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinGadgetSurface

/-- info: 'pinGluedExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinGluedExact

/-- info: 'pinEvenAway' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinEvenAway

/-- info: 'pinPathParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pinPathParity
