import HananiTutteGenusThree.ColoredArcs
import HananiTutteGenusThree.CrossingSpokes

namespace HananiTutteGenusThree.Planarization

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

/-- The actual point of the triangulated surface at a planarization vertex. -/
noncomputable def vertexSite (v : V) : Poly concreteRibbon.surface :=
  ⟨(⊤ : AbstractSimplicialComplex W).vertex (.vertex v),
    by change ((⊤ : AbstractSimplicialComplex W).vertex (RibbonData.Point.vertex v)).val.support ∈ concreteRibbon.surface
       rw [support_vertex]
       exact concreteRibbon.singleton_mem_surface _⟩

@[simp] theorem support_vertexSite (v : V) :
    (vertexSite v).val.val.support = {RibbonData.Point.vertex v} := by
  exact support_vertex _ _

theorem vertexSite_injective : Function.Injective vertexSite := by
  intro v w h
  have h' := congrArg (fun x : Poly concreteRibbon.surface => x.val.val.support) h
  simpa only [support_vertexSite,Finset.singleton_inj,RibbonData.Point.vertex.injEq] using h'

theorem node_get (c j : Nat) (hj : j<(row expandedNodes c).length) :
    node c j = (row expandedNodes c)[j] := by
  unfold node lg
  rw [List.getElem?_eq_getElem hj]
  rfl

theorem node_mem (c j : Nat) (hj : j<(row expandedNodes c).length) :
    node c j ∈ row expandedNodes c := by
  rw [node_get c j hj]
  exact List.getElem_mem hj

theorem code_of_node {c j : Nat} (hc:c<12) (hj:j<(row expandedNodes c).length) :
    encode (decode (node c j)) = node c j :=
  encode_decode (by have := validNode_bound (nodeProps c j hc hj).1; omega)

theorem vertexSite_of_support (x : Poly concreteRibbon.surface) (v : V)
    (h : x.val.val.support={RibbonData.Point.vertex v}) : x=vertexSite v := by
  apply Subtype.ext
  exact Realization.eq_vertex_of_support_eq _ x.val h

/-- An actual vertex center is on an original edge exactly when the corresponding
color is incident in the planarized graph. -/
theorem vertexSite_mem_colorArc (c : Fin 12) (v : V) :
    vertexSite v ∈ range (colorArc c) ↔ incidentColor v.val c.val=true := by
  have hm := vertexMemberProps c.val v.val c.isLt v.isLt
  change (row expandedNodes c.val).contains v.val = incidentColor v.val c.val at hm
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk,_,hs⟩ := colorArc_support c t
    have hklen : k+1<(row expandedNodes c.val).length := by rw [← colorN_len c]; omega
    rw [ht,support_vertexSite] at hs
    have hh : RibbonData.Point.vertex v ∈
        ({decode (node c.val k),decode (node c.val (k+1))} : Finset W) :=
      hs (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rw [← hm,List.contains_iff_mem]
    rcases hh with hh|hh
    · have he := congrArg encode hh
      change v.val=encode (decode (node c.val k)) at he
      rw [code_of_node c.isLt (by omega)] at he
      rw [he]
      exact node_mem c.val k (by omega)
    · have he := congrArg encode hh
      change v.val=encode (decode (node c.val (k+1))) at he
      rw [code_of_node c.isLt hklen] at he
      rw [he]
      exact node_mem c.val (k+1) hklen
  · intro h
    rw [← hm,List.contains_iff_mem] at h
    obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.1 h
    let i : Fin (colorN c+1) := ⟨j,by rwa [colorN_len c]⟩
    let t : ColorInterval c := ⟨j,⟨by positivity,by
      have hh : j≤colorN c := by rw [← colorN_len c] at hj; omega
      exact_mod_cast hh⟩⟩
    have hi : colorPos c i=RibbonData.Point.vertex v := by
      change decode (node c.val j)=_
      rw [node_get c.val j hj,hget]
      exact decode_vertex v
    refine ⟨t,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [colorArc_integer c i t rfl,hi]
    rfl

/-- Distinct original PL arcs meet exactly at the vertex centers incident with both colors. -/
theorem common_points_exact (c c' : Fin 12) (hne : c≠c') :
    range (colorArc c) ∩ range (colorArc c') =
      vertexSite '' {v : V | incidentColor v.val c.val=true ∧ incidentColor v.val c'.val=true} := by
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
    obtain ⟨v,hv⟩ := colorArc_support_vertex c c' hne t u hu.symm
    have he := vertexSite_of_support (colorArc c t) v hv
    exact ⟨v,⟨(vertexSite_mem_colorArc c v).1 ⟨t,he⟩,
      (vertexSite_mem_colorArc c' v).1 ⟨u,hu.trans he⟩⟩,he.symm⟩
  · rintro ⟨v,⟨hv,hv'⟩,rfl⟩
    exact ⟨(vertexSite_mem_colorArc c v).2 hv,(vertexSite_mem_colorArc c' v).2 hv'⟩

/-- The geometric arc uses straight segments between two consecutive integer parameters. -/
theorem colorArc_affine (c : Fin 12) {k : Nat} (hk:k<colorN c) (t : ColorInterval c)
    (ht : t.val∈ Icc (k:ℝ) (k+1:ℕ)) :
    coord concreteRibbon.surface (colorArc c t) =
      basisAt (colorPos c) k+(t.val-k) • (basisAt (colorPos c) (k+1)-basisAt (colorPos c) k) := by
  rw [colorArc_coord,arcCoord_affine _ (colorPos_injective c) hk ht]

/-- The actual arc passes through the indicated vertex center at an internal integer, using
the two opposite spokes of the four-dart rotation. Its adjacent pieces are affine
by colorArc_affine. -/
theorem arc_uses_opposite_ports (c : Fin 12) (v : V) (hv:5≤v.val)
    (h : incidentColor v.val c.val=true) :
    ∃ j k : Nat, 0<j ∧ j+1<(row expandedNodes c.val).length ∧ k<4 ∧
      decode (node c.val j)=RibbonData.Point.vertex v ∧
      decode (node c.val (j-1))=decode (1226+lg (row rotations v.val) k) ∧
      decode (node c.val (j+1))=decode (1226+lg (row rotations v.val) ((k+2)%4)) ∧
      color (lg (row rotations v.val) k)=c.val := by
  let j := (row expandedNodes c.val).idxOf v.val
  let k := (row rotations v.val).idxOf (node c.val (j-1)-1226)
  obtain ⟨hj,hj',hsite,hk,hprev,hnext⟩ := spokeProps c.val v.val c.isLt v.isLt ⟨hv,h⟩
  have howner := (nodeProps c.val (j-1) c.isLt (by omega)).2.2
  have hp : 306≤node c.val (j-1) := by rw [hprev]; omega
  have hcol := howner hp
  rw [hprev] at hcol
  change nonVertexOwner (1226+lg (row rotations v.val) k)=c.val at hcol
  have hcol' : color (lg (row rotations v.val) k)=c.val := by
    have hh : ¬1226+lg (row rotations v.val) k<920 := by omega
    simpa [nonVertexOwner,color,hh] using hcol
  refine ⟨j,k,hj,hj',hk,?_,congrArg decode hprev,congrArg decode hnext,hcol'⟩
  rw [hsite]
  exact decode_vertex v

theorem color_of_rotation_index (v : V) (hv:5≤v.val) (k : Nat) (hk:k<4) :
    color (lg (row rotations v.val) k) =
      color (lg (row rotations v.val) (k%2)) := by
  obtain ⟨_,h02,h13,_,_⟩ := crossingLocalProps v.val v.isLt hv
  interval_cases k <;> simp [h02,h13]

/-- Proper PL crossing in the exact cyclic link: each of two arcs uses a pair of opposite
spokes, and the two pairs alternate. This specifies the local model of a crossing in the
triangulated surface, with the actual arc pieces affine. -/
theorem actual_alternating_crossing (c c' : Fin 12) (hne:c≠c') (v : V) (hv:5≤v.val)
    (h : incidentColor v.val c.val=true) (h' : incidentColor v.val c'.val=true) :
    ∃ j j' k k' : Nat,
      0<j ∧ j+1<(row expandedNodes c.val).length ∧
      0<j' ∧ j'+1<(row expandedNodes c'.val).length ∧
      k<4 ∧ k'<4 ∧ k%2≠k'%2 ∧
      decode (node c.val j)=RibbonData.Point.vertex v ∧
      decode (node c'.val j')=RibbonData.Point.vertex v ∧
      decode (node c.val (j-1))=decode (1226+lg (row rotations v.val) k) ∧
      decode (node c.val (j+1))=decode (1226+lg (row rotations v.val) ((k+2)%4)) ∧
      decode (node c'.val (j'-1))=decode (1226+lg (row rotations v.val) k') ∧
      decode (node c'.val (j'+1))=decode (1226+lg (row rotations v.val) ((k'+2)%4)) := by
  obtain ⟨j,k,hj,hj',hk,hv1,hv2,hv3,hc⟩ := arc_uses_opposite_ports c v hv h
  obtain ⟨j',k',hj1,hj2,hk',hv1',hv2',hv3',hc'⟩ := arc_uses_opposite_ports c' v hv h'
  have hpar : k%2≠k'%2 := by
    intro he
    apply hne
    apply Fin.ext
    rw [← hc,← hc',color_of_rotation_index v hv k hk,color_of_rotation_index v hv k' hk',he]
  exact ⟨j,j',k,k',hj,hj',hj1,hj2,hk,hk',hpar,hv1,hv1',hv2,hv3,hv2',hv3'⟩

#print axioms vertexSite_mem_colorArc
#print axioms common_points_exact
#print axioms actual_alternating_crossing

end HananiTutteGenusThree.Planarization
