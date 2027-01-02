import HananiTutteGenusThree.UpperGadgetParity

/-!
# Packaged gadget parity statements with finiteness

`ncard` of an infinite set is zero, so a parity statement about `ncard` says nothing unless the
set is finite. These versions of `genusTwoIndependentlyEvenGadget` and
`genusTwoGadgetEvenAwayFromTerminals` also assert that the intersection sets are finite.
-/

namespace HananiTutteGenusThree.Planarization

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set
open TopComb.TriangulatedSurfaces

/-- Any two distinct colour arcs meet in a finite set. -/
theorem colorArc_inter_finite (c c' : Fin 12) (hne : c≠c') :
    (range (colorArc c) ∩ range (colorArc c')).Finite := by
  rw [common_points_exact c c' hne]
  exact toFinite _

/-- The relative independently-even drawing of the gadget, with finite intersections. -/
theorem genusTwoIndependentlyEvenGadget_finite :
    Nonempty (Poly concreteRibbon.surface ≃ₜ WordSpace (SurfaceType.orientable 2).word) ∧
    (∀ c : Fin 12, Topology.IsClosedEmbedding (colorArc c)) ∧
    (∀ c : Fin 12, colorArc c (startParam c)=vertexSite (originalStart c) ∧
      colorArc c (endParam c)=vertexSite (originalEnd c)) ∧
    (∀ c c' : Fin 12, c≠c' → (range (colorArc c) ∩ range (colorArc c')).Finite) ∧
    (∀ c c' : Fin 12, Independent c c' →
      (range (colorArc c) ∩ range (colorArc c')).ncard%2=0) ∧
    (∀ v : V, v.val<5 →
      (row rotations v.val).map (originalDartLabel v.val)=row originalRotations v.val) :=
  ⟨genusTwoIndependentlyEvenGadget.1,genusTwoIndependentlyEvenGadget.2.1,
    genusTwoIndependentlyEvenGadget.2.2.1,colorArc_inter_finite,
    genusTwoIndependentlyEvenGadget.2.2.2.1,genusTwoIndependentlyEvenGadget.2.2.2.2⟩

/-- The gadget drawing with evenness away from the terminals, with finite intersections. -/
theorem genusTwoGadgetEvenAwayFromTerminals_finite :
    Nonempty (Poly concreteRibbon.surface ≃ₜ WordSpace (SurfaceType.orientable 2).word) ∧
    (∀ c : Fin 12, Topology.IsClosedEmbedding (colorArc c)) ∧
    (∀ c : Fin 12, colorArc c (startParam c)=vertexSite (originalStart c) ∧
      colorArc c (endParam c)=vertexSite (originalEnd c)) ∧
    (∀ c c' : Fin 12, c≠c' → (range (colorArc c) ∩ range (colorArc c')).Finite) ∧
    (∀ c c' : Fin 12, (ag originalEdges c.val).1≠(ag originalEdges c'.val).1 →
      ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).Finite ∧
      ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).ncard % 2 = 0) ∧
    (∀ v : V, v.val<5 →
      (row rotations v.val).map (originalDartLabel v.val)=row originalRotations v.val) :=
  ⟨genusTwoIndependentlyEvenGadget.1,genusTwoIndependentlyEvenGadget.2.1,
    genusTwoIndependentlyEvenGadget.2.2.1,colorArc_inter_finite,even_away_from_terminals,
    genusTwoIndependentlyEvenGadget.2.2.2.2⟩

end HananiTutteGenusThree.Planarization
