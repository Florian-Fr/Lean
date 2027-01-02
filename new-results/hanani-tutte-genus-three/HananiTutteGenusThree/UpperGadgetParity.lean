import HananiTutteGenusThree.GadgetDrawing

/-!
# Evenness of the relative gadget drawing away from the terminals

`genusTwoIndependentlyEvenGadget` states evenness only for pairs of gadget edges without a
common endpoint. After gluing, two gadget edges that meet only at the terminal `P` or `Q`
become independent edges of `K`. This module exposes, from the same verified certificate, that
every two colour arcs with different star centres meet in an even number of points away from
the two terminal vertex points.
-/

namespace HananiTutteGenusThree.Planarization

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set
open TopComb.TriangulatedSurfaces

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Crossing vertices common to two colours, away from the terminals. -/
def commonAway (c c' : Nat) : List Nat :=
  (List.range 306).filter (fun v => incidentColor v c && incidentColor v c' && v != 3 && v != 4)

theorem commonAway_even : ∀ c c' : Fin 12, (ag originalEdges c.val).1≠(ag originalEdges c'.val).1 →
    (commonAway c.val c'.val).length % 2 = 0 := by
  decide

theorem terminal_lt3 : (3:Nat)<306 := by omega
theorem terminal_lt4 : (4:Nat)<306 := by omega

/-- The two terminal vertex points `P` and `Q` of the gadget drawing. -/
noncomputable def terminalSites : Set (Poly concreteRibbon.surface) :=
  {vertexSite ⟨3,terminal_lt3⟩,vertexSite ⟨4,terminal_lt4⟩}

theorem away_eq (c c' : Fin 12) (hne : c≠c') :
    (range (colorArc c) ∩ range (colorArc c')) \ terminalSites =
      vertexSite '' {v : V | v.val ∈ commonAway c.val c'.val} := by
  rw [common_points_exact c c' hne]
  ext x
  constructor
  · rintro ⟨⟨v,⟨h1,h2⟩,rfl⟩,hx⟩
    refine ⟨v,?_,rfl⟩
    simp only [terminalSites,mem_insert_iff,mem_singleton_iff] at hx
    have h3 : v.val≠3 := fun h => hx (.inl (congrArg vertexSite (Fin.ext h)))
    have h4 : v.val≠4 := fun h => hx (.inr (congrArg vertexSite (Fin.ext h)))
    simp [commonAway,h1,h2,h3,h4]
  · rintro ⟨v,hv,rfl⟩
    simp only [commonAway,List.mem_filter,List.mem_range,Bool.and_eq_true,bne_iff_ne,
      ne_eq] at hv
    obtain ⟨-,⟨⟨h1,h2⟩,h3⟩,h4⟩ := hv
    refine ⟨⟨v,⟨h1,h2⟩,rfl⟩,?_⟩
    simp only [terminalSites,mem_insert_iff,mem_singleton_iff]
    rintro (h|h) <;> have := congrArg Fin.val (vertexSite_injective h) <;> simp_all

theorem away_ncard (c c' : Fin 12) :
    ({v : V | v.val ∈ commonAway c.val c'.val} : Set V).ncard =
      (commonAway c.val c'.val).length := by
  have heq : (fun v : V => v.val) '' {v : V | v.val ∈ commonAway c.val c'.val} =
      ((commonAway c.val c'.val).toFinset : Set Nat) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact List.mem_toFinset.2 hv
    · intro hx
      have hv := List.mem_toFinset.1 hx
      have hb : x<306 := by
        simp only [commonAway,List.mem_filter,List.mem_range] at hv
        exact hv.1
      exact ⟨⟨x,hb⟩,hv,rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective,heq,Set.ncard_coe_finset]
  exact List.toFinset_card_of_nodup ((List.nodup_range).filter _)

/-- **Strengthened gadget parity.** In the verified genus-two relative drawing, two colour arcs
whose star centres differ meet, away from the terminal points `P` and `Q`, in a finite set of
even cardinality. This covers the independent pairs of the original theorem and the pairs that
share only `P` or only `Q`. -/
theorem even_away_from_terminals (c c' : Fin 12)
    (hc : (ag originalEdges c.val).1≠(ag originalEdges c'.val).1) :
    ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).Finite ∧
      ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).ncard % 2 = 0 := by
  have hne : c≠c' := by rintro rfl; exact hc rfl
  rw [away_eq c c' hne]
  refine ⟨toFinite _,?_⟩
  rw [ncard_image_of_injective _ vertexSite_injective,away_ncard]
  exact commonAway_even c c' hc

/-- The packaged relative drawing with the strengthened parity statement. -/
theorem genusTwoGadgetEvenAwayFromTerminals :
    Nonempty (Poly concreteRibbon.surface ≃ₜ WordSpace (SurfaceType.orientable 2).word) ∧
    (∀ c : Fin 12, Topology.IsClosedEmbedding (colorArc c)) ∧
    (∀ c : Fin 12, colorArc c (startParam c)=vertexSite (originalStart c) ∧
      colorArc c (endParam c)=vertexSite (originalEnd c)) ∧
    (∀ c c' : Fin 12, (ag originalEdges c.val).1≠(ag originalEdges c'.val).1 →
      ((range (colorArc c) ∩ range (colorArc c')) \ terminalSites).ncard % 2 = 0) ∧
    (∀ v : V, v.val<5 →
      (row rotations v.val).map (originalDartLabel v.val)=row originalRotations v.val) :=
  ⟨genusTwoIndependentlyEvenGadget.1,genusTwoIndependentlyEvenGadget.2.1,
    genusTwoIndependentlyEvenGadget.2.2.1,fun c c' h => (even_away_from_terminals c c' h).2,
    genusTwoIndependentlyEvenGadget.2.2.2.2⟩

end HananiTutteGenusThree.Planarization
