import HananiTutteGenusThree.PLArc
import HananiTutteGenusThree.ConcreteRibbon
import HananiTutteGenusThree.ColorPathChecks

namespace HananiTutteGenusThree.Planarization

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

abbrev W := RibbonData.Point D V E F

def encode : W → Nat
  | .vertex v => v.val
  | .edge e => 306+e.val
  | .face f => 920+f.val
  | .l d => 1226+d.val
  | .r d => 2454+d.val

def decode (x : Nat) : W :=
  if h : x<306 then .vertex ⟨x,h⟩
  else if h : x<920 then .edge ⟨x-306,by omega⟩
  else if h : x<1226 then .face ⟨x-920,by omega⟩
  else if h : x<2454 then .l ⟨x-1226,by omega⟩
  else .r ⟨(x-2454)%1228,by omega⟩

theorem validNode_bound {x : Nat} (h : ValidNode x) : x<2454 := by
  unfold ValidNode at h
  omega

theorem encode_decode {x : Nat} (h : x<3682) : encode (decode x)=x := by
  unfold decode
  split_ifs <;> simp [encode]
  · omega
  · omega
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

@[simp] theorem decode_vertex (v : V) : decode v.val = .vertex v := by
  simp [decode,v.isLt]

@[simp] theorem decode_edge (e : E) : decode (306+e.val) = .edge e := by
  have h1 : ¬306+e.val<306 := by omega
  have h2 : 306+e.val<920 := by omega
  simp [decode,h1,h2]

@[simp] theorem decode_left (d : D) : decode (1226+d.val) = .l d := by
  have h1 : ¬1226+d.val<306 := by omega
  have h2 : ¬1226+d.val<920 := by omega
  have h3 : ¬1226+d.val<1226 := by omega
  have h4 : 1226+d.val<2454 := by omega
  simp [decode,h1,h2,h3,h4]

theorem low_code_vertex {x : Nat} (h : x<306) :
    ∃ v : V, decode x = .vertex v := ⟨⟨x,h⟩,by simp [decode,h]⟩

def subdivisionAt (d : D) (k : Nat) : W :=
  match k with
  | 0 => .vertex (vertexMap d)
  | 1 => .l d
  | 2 => .edge (edgeMap d)
  | 3 => .l (revMap d)
  | _ => .vertex (vertexMap (revMap d))

theorem decode_dartNode (d : D) (k : Nat) (hk : k≤4) :
    decode (dartNode d.val k) = subdivisionAt d k := by
  interval_cases k
  · exact decode_vertex (vertexMap d)
  · exact decode_left d
  · exact decode_edge (edgeMap d)
  · exact decode_left (revMap d)
  · exact decode_vertex (vertexMap (revMap d))

theorem subdivisionEdge (d : D) (k : Nat) (hk : k<4) :
    ({subdivisionAt d k,subdivisionAt d (k+1)} : Finset W) ∈ concreteRibbon.ribbonGraph := by
  apply le_iSup concreteRibbon.dartPathComplex d
  change ({subdivisionAt d k,subdivisionAt d (k+1)} : Finset W) ∈ concreteRibbon.dartPathComplex d
  apply mem_generated.2
  refine ⟨by simp,_,?_,subset_rfl⟩
  interval_cases k <;> simp [subdivisionAt,concreteRibbon,RibbonData.dartPathComplex,revPerm]

def colorN (c : Fin 12) : Nat := (row expandedNodes c.val).length-1

theorem colorN_len (c : Fin 12) : colorN c+1 = (row expandedNodes c.val).length := by
  have h := nodeCount_pos c.val c.isLt
  unfold colorN
  omega

theorem colorN_pos (c : Fin 12) : 0<colorN c := by
  have h := nodeCount_pos c.val c.isLt
  unfold colorN
  omega

def colorPos (c : Fin 12) (i : Fin (colorN c+1)) : W := decode (node c.val i.val)

theorem colorPos_injective (c : Fin 12) : Function.Injective (colorPos c) := by
  intro i j h
  have hi := nodeProps c.val i.val c.isLt (by rw [← colorN_len c]; exact i.isLt)
  have hj := nodeProps c.val j.val c.isLt (by rw [← colorN_len c]; exact j.isLt)
  have hcode := congrArg encode h
  change encode (decode (node c.val i.val)) = encode (decode (node c.val j.val)) at hcode
  rw [encode_decode (x:=node c.val i.val) (by have := validNode_bound hi.1; omega),
    encode_decode (x:=node c.val j.val) (by have := validNode_bound hj.1; omega)] at hcode
  apply Fin.ext
  rw [← hi.2.1,← hj.2.1,hcode]

theorem vertexAt_color (c : Fin 12) (k : Nat) (hk : k≤colorN c) :
    vertexAt (colorPos c) k = decode (node c.val k) := by
  simp [vertexAt,colorPos,Nat.mod_eq_of_lt (show k<colorN c+1 by omega)]

theorem colorEdge (c : Fin 12) (k : Nat) (hk : k<colorN c) :
    ({vertexAt (colorPos c) k,vertexAt (colorPos c) (k+1)} : Finset W) ∈ concreteRibbon.ribbonGraph := by
  have h := stepProps c.val k c.isLt (by rw [← colorN_len c]; omega)
  obtain ⟨hd,_,ha,hb,_⟩ := h
  let d : D := ⟨lg (row paths c.val) (k/4),hd⟩
  change node c.val k = dartNode d.val (k%4) at ha
  change node c.val (k+1) = dartNode d.val (k%4+1) at hb
  rw [vertexAt_color c k hk.le,vertexAt_color c (k+1) (by omega),ha,hb,
    decode_dartNode d (k%4) (by omega),decode_dartNode d (k%4+1) (by omega)]
  exact subdivisionEdge d (k%4) (by omega)

abbrev ColorInterval (c : Fin 12) := Icc (0:ℝ) ((colorN c:Nat):ℝ)

theorem exists_colorArc (c : Fin 12) :
    ∃ g : C(ColorInterval c,Poly concreteRibbon.surface),
      Topology.IsClosedEmbedding g ∧
      (∀ t : ColorInterval c, coord concreteRibbon.surface (g t)=arcCoord (colorPos c) t.val) ∧
      (∀ i : Fin (colorN c+1), ∀ t : ColorInterval c, t.val=i.val →
        (g t).val.val = Finsupp.single (colorPos c i) 1) ∧
      (∀ t : ColorInterval c, ∃ k<colorN c, t.val∈Icc (k:ℝ) (k+1:ℕ) ∧
        (g t).val.val.support ⊆ {vertexAt (colorPos c) k,vertexAt (colorPos c) (k+1)}) :=
  exists_embedded_PL_arc (colorPos c) concreteRibbon.surface (colorN_pos c)
    (colorPos_injective c) (fun k hk => concreteRibbon.ribbonGraph_le (colorEdge c k hk))

noncomputable def colorArc (c : Fin 12) : C(ColorInterval c,Poly concreteRibbon.surface) :=
  Classical.choose (exists_colorArc c)

theorem colorArc_closedEmbedding (c : Fin 12) : Topology.IsClosedEmbedding (colorArc c) :=
  (Classical.choose_spec (exists_colorArc c)).1

theorem colorArc_coord (c : Fin 12) (t : ColorInterval c) :
    coord concreteRibbon.surface (colorArc c t)=arcCoord (colorPos c) t.val :=
  (Classical.choose_spec (exists_colorArc c)).2.1 t

theorem colorArc_integer (c : Fin 12) (i : Fin (colorN c+1))
    (t : ColorInterval c) (ht : t.val=i.val) :
    (colorArc c t).val.val = Finsupp.single (colorPos c i) 1 :=
  (Classical.choose_spec (exists_colorArc c)).2.2.1 i t ht

theorem colorArc_support (c : Fin 12) (t : ColorInterval c) :
    ∃ k<colorN c, t.val∈Icc (k:ℝ) (k+1:ℕ) ∧
      (colorArc c t).val.val.support ⊆ {decode (node c.val k),decode (node c.val (k+1))} := by
  obtain ⟨k,hk,ht,hs⟩ := (Classical.choose_spec (exists_colorArc c)).2.2.2 t
  exact ⟨k,hk,ht,by simpa only [colorArc,vertexAt_color c k hk.le,vertexAt_color c (k+1) (by omega)] using hs⟩

/-- A common vertex of two different colored paths must be one of the original
planarization's vertex centers; no port or edge center can be shared. -/
theorem common_node (c c' : Fin 12) (hne : c≠c') (i j : Nat)
    (hi : i<(row expandedNodes c.val).length) (hj : j<(row expandedNodes c'.val).length)
    (he : decode (node c.val i) = decode (node c'.val j)) :
    node c.val i<306 := by
  have h1 := nodeProps c.val i c.isLt hi
  have h2 := nodeProps c'.val j c'.isLt hj
  have heq := congrArg encode he
  rw [encode_decode (by have := validNode_bound h1.1; omega),
    encode_decode (by have := validNode_bound h2.1; omega)] at heq
  by_contra! h
  have hh1 := h1.2.2 h
  have hh2 := h2.2.2 (by omega)
  exact hne (Fin.ext (hh1.symm.trans ((congrArg nonVertexOwner heq).trans hh2)))

theorem colorArc_support_vertex (c c' : Fin 12) (hne : c≠c')
    (t : ColorInterval c) (u : ColorInterval c') (he : colorArc c t=colorArc c' u) :
    ∃ v : V, (colorArc c t).val.val.support = {RibbonData.Point.vertex v} := by
  obtain ⟨k,hk,_,hs⟩ := colorArc_support c t
  obtain ⟨j,hj,_,ht⟩ := colorArc_support c' u
  rw [← he] at ht
  have hklen : k+1<(row expandedNodes c.val).length := by rw [← colorN_len c]; omega
  have hjlen : j+1<(row expandedNodes c'.val).length := by rw [← colorN_len c']; omega
  have hlow : ∀ x ∈ (colorArc c t).val.val.support, ∃ i : Nat,
      (i=k ∨ i=k+1) ∧ x=decode (node c.val i) ∧ node c.val i<306 := by
    intro x hx
    have h1 := hs hx
    have h2 := ht hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact ⟨k,.inl rfl,h1,common_node c c' hne k j (by omega) (by omega) (h1.symm.trans h2)⟩
    · exact ⟨k,.inl rfl,h1,common_node c c' hne k (j+1) (by omega) hjlen (h1.symm.trans h2)⟩
    · exact ⟨k+1,.inr rfl,h1,common_node c c' hne (k+1) j hklen (by omega) (h1.symm.trans h2)⟩
    · exact ⟨k+1,.inr rfl,h1,common_node c c' hne (k+1) (j+1) hklen hjlen (h1.symm.trans h2)⟩
  have hneSupport : (colorArc c t).val.val.support.Nonempty :=
    (concreteRibbon.surface.isRelLowerSet_faces (colorArc c t).prop).1
  obtain ⟨x,hx⟩ := hneSupport
  obtain ⟨i,hi,hxi,hilow⟩ := hlow x hx
  obtain ⟨v,hv⟩ := low_code_vertex hilow
  refine ⟨v,Finset.eq_singleton_iff_unique_mem.2 ⟨?_,?_⟩⟩
  · rwa [← hv,← hxi]
  · intro y hy
    obtain ⟨i',hi',hyi,hilow'⟩ := hlow y hy
    have hstep := (stepProps c.val k c.isLt hklen).2.2.2.2
    have hii : i'=i := by
      rcases hi with h|h <;> rcases hi' with h'|h'
      · omega
      · rw [h] at hilow
        rw [h'] at hilow'
        omega
      · rw [h] at hilow
        rw [h'] at hilow'
        omega
      · omega
    rw [hyi,hii,hv]

#print axioms colorArc_closedEmbedding
#print axioms colorArc_support_vertex

end HananiTutteGenusThree.Planarization
