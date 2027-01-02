import HananiTutteGenusThree.CrossingParity

namespace HananiTutteGenusThree.Planarization

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set TopComb.TriangulatedSurfaces

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem original_endpoints_bound (c : Fin 12) :
    (ag originalEdges c.val).1<5 ∧ (ag originalEdges c.val).2<5 := by
  have h : checkRange 0 12 (fun j => decide ((ag originalEdges j).1<5 ∧ (ag originalEdges j).2<5))=true := by decide
  exact of_decide_eq_true (checkRange_sound h (by omega) (by omega))

def originalStart (c : Fin 12) : V := ⟨(ag originalEdges c.val).1,
  by have := (original_endpoints_bound c).1; omega⟩
def originalEnd (c : Fin 12) : V := ⟨(ag originalEdges c.val).2,
  by have := (original_endpoints_bound c).2; omega⟩

noncomputable def startParam (c : Fin 12) : ColorInterval c := ⟨0,by simp⟩
noncomputable def endParam (c : Fin 12) : ColorInterval c := ⟨colorN c,by simp⟩

theorem colorArc_start (c : Fin 12) :
    colorArc c (startParam c) = vertexSite (originalStart c) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [colorArc_integer c ⟨0,by omega⟩ (startParam c) rfl]
  change Finsupp.single (decode (node c.val 0)) 1 = Finsupp.single (RibbonData.Point.vertex (originalStart c)) 1
  rw [(endpointCodes c.val c.isLt).1]
  exact congrArg (fun x : W => Finsupp.single x (1:ℝ)) (decode_vertex (originalStart c))

theorem colorArc_end (c : Fin 12) :
    colorArc c (endParam c) = vertexSite (originalEnd c) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [colorArc_integer c ⟨colorN c,by omega⟩ (endParam c) rfl]
  change Finsupp.single (decode (node c.val ((row expandedNodes c.val).length-1))) 1 =
    Finsupp.single (RibbonData.Point.vertex (originalEnd c)) 1
  rw [(endpointCodes c.val c.isLt).2]
  exact congrArg (fun x : W => Finsupp.single x (1:ℝ)) (decode_vertex (originalEnd c))

/-- An arc contains no original graph vertex except its own endpoints, and never passes
through an endpoint at an interior parameter. -/
theorem no_other_original_vertices (c : Fin 12) (v : V) (hv:v.val<5) (t : ColorInterval c)
    (h : colorArc c t=vertexSite v) :
    (v=originalStart c ∧ t=startParam c) ∨ (v=originalEnd c ∧ t=endParam c) := by
  have hi := (vertexSite_mem_colorArc c v).1 ⟨t,h⟩
  have h' := (endpoint_incident c.val v.val c.isLt hv).1 hi
  rcases h' with hs|he
  · have hv' : v=originalStart c := Fin.ext hs
    left
    refine ⟨hv',?_⟩
    apply (colorArc_closedEmbedding c).isEmbedding.injective
    rw [h,hv',colorArc_start]
  · have hv' : v=originalEnd c := Fin.ext he
    right
    refine ⟨hv',?_⟩
    apply (colorArc_closedEmbedding c).isEmbedding.injective
    rw [h,hv',colorArc_end]

def EndpointSpokeProps (c : Nat) : Prop :=
  let p := row paths c
  let a := lg p 0
  let b := rev (lg p (p.length-1))
  a<1228 ∧ b<1228 ∧ tail a=(ag originalEdges c).1 ∧ tail b=(ag originalEdges c).2 ∧
    node c 1=1226+a ∧ node c ((row expandedNodes c).length-2)=1226+b ∧
    (row rotations (tail a)).contains a=true ∧ (row rotations (tail b)).contains b=true ∧
    color a=c ∧ color b=c
instance (c : Nat) : Decidable (EndpointSpokeProps c) := by unfold EndpointSpokeProps; infer_instance

theorem endpoint_spokeProps (c : Nat) (hc:c<12) : EndpointSpokeProps c := by
  have h : checkRange 0 12 (fun j => decide (EndpointSpokeProps j))=true := by decide
  exact of_decide_eq_true (checkRange_sound h (by omega) (by omega))

/-- Exact first/last port and prescribed terminal identity of every colored arc. -/
theorem endpoint_ports (c : Fin 12) :
    ∃ a b : D, vertexMap a=originalStart c ∧ vertexMap b=originalEnd c ∧
      color a.val=c.val ∧ color b.val=c.val ∧
      decode (node c.val 1)=RibbonData.Point.l a ∧
      decode (node c.val (colorN c-1))=RibbonData.Point.l b := by
  obtain ⟨ha,hb,ht1,ht2,hp1,hp2,_,_,hc1,hc2⟩ := endpoint_spokeProps c.val c.isLt
  let a : D := ⟨lg (row paths c.val) 0,ha⟩
  let b : D := ⟨rev (lg (row paths c.val) ((row paths c.val).length-1)),hb⟩
  refine ⟨a,b,Fin.ext ht1,Fin.ext ht2,hc1,hc2,?_,?_⟩
  · rw [hp1]
    exact decode_left a
  · have hLen : colorN c-1=(row expandedNodes c.val).length-2 := by unfold colorN; omega
    rw [hLen,hp2]
    exact decode_left b

/-- Map the actual original-vertex cyclic link spokes to the twelve original edge darts. -/
def originalDartLabel (v d : Nat) : Nat :=
  let e := color d
  2*e+(if (ag originalEdges e).1=v then 0 else 1)

theorem original_rotation_exact (v : V) (hv:v.val<5) :
    (row rotations v.val).map (originalDartLabel v.val)=row originalRotations v.val := by
  have h := crossingCheck_valid v.val v.isLt
  change (row rotations v.val).map (fun d => originalDartLabel v.val d)=row originalRotations v.val
  simpa [crossingCheck,hv,originalDartLabel] using h

/-- The actual relative independently-even drawing: twelve embedded PL arcs between the
five specified graph vertices in a genuine orientable genus-two surface, with independently
even intersection counts and prescribed cyclic terminal orders. -/
theorem genusTwoIndependentlyEvenGadget :
    Nonempty (Poly concreteRibbon.surface ≃ₜ WordSpace (SurfaceType.orientable 2).word) ∧
    (∀ c : Fin 12, Topology.IsClosedEmbedding (colorArc c)) ∧
    (∀ c : Fin 12, colorArc c (startParam c)=vertexSite (originalStart c) ∧
      colorArc c (endParam c)=vertexSite (originalEnd c)) ∧
    (∀ c c' : Fin 12, Independent c c' →
      (range (colorArc c) ∩ range (colorArc c')).ncard%2=0) ∧
    (∀ v : V, v.val<5 →
      (row rotations v.val).map (originalDartLabel v.val)=row originalRotations v.val) := by
  exact ⟨planarization_surface.1,colorArc_closedEmbedding,
    fun c => ⟨colorArc_start c,colorArc_end c⟩,independent_even,original_rotation_exact⟩

#print axioms endpoint_ports
#print axioms no_other_original_vertices
#print axioms genusTwoIndependentlyEvenGadget

end HananiTutteGenusThree.Planarization
