import HananiTutteGenusThree.UpperArcPL
import HananiTutteGenusThree.UpperGenusThree

/-!
# Crossing vertices of the glued gadget

The glued drawing is rebuilt with PL arcs that carry their explicit coordinates
(`gluedDrawingPL`); its vertex points, arcs and intersection sets are those of `UpperDrawing`.

The finite certificate is checked at each of the `301` crossing vertices of the planarization:
the rotation has four darts, the successor in the rotation is the certificate's, and the colours
alternate, `a, b, a, b` with `a ≠ b`. Every dart at a crossing vertex appears in its rotation.
Consequently a colour path through a crossing vertex uses two opposite ports, and two different
colour paths through it use alternating ports.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Set
open HananiTutteGenusThree.Planarization
open TopComb.Nerve

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The drawing with PL arcs -/

section PLDrawing

variable {m k nf : Nat} (I : InnerData m k nf) {hk : 3≤k} (SW : StarWalks I hk)

local notation "GR" => gluedRibbon I

noncomputable def kArcPL (e : KEdge) : WalkArcPL GR (kWalk I SW e) :=
  walkArcPL GR (kWalk I SW e) (kWalk_simple I SW e)

/-- The drawing of `K` in the glued surface, along PL arcs. -/
noncomputable def gluedDrawingPL : KDrawing (Poly (GR).surface) where
  site v := vertexSite GR (uK hk v)
  site_injective := (vertexSite_injective GR).comp (uK_injective hk)
  arc e := (kArcPL I SW e).g.comp (reparam I SW e : C(unitInterval,_))
  arc_embedding e := (kArcPL I SW e).emb.comp (reparam I SW e).isClosedEmbedding
  arc_zero e := by
    change (kArcPL I SW e).g (reparam I SW e 0) = _
    rw [reparam_zero]
    have h := (kArcPL I SW e).toWalkArc.at_vertex 0 (by omega)
    simp only [Nat.mul_zero] at h
    rw [h,kWalk_start]
  arc_one e := by
    change (kArcPL I SW e).g (reparam I SW e 1) = _
    rw [reparam_one,(kArcPL I SW e).toWalkArc.at_vertex _ le_rfl,kWalk_finish]
  arc_vertex e v t h := by
    have hm : vertexSite GR (uK hk v) ∈ range (kArcPL I SW e).g :=
      ⟨reparam I SW e t,h⟩
    obtain ⟨i,hi,hv⟩ := ((kArcPL I SW e).toWalkArc.mem_range_vertexSite _).1 hm
    exact kWalk_vertex I SW e v i hi hv

theorem gluedDrawingPL_range (e : KEdge) :
    range ((gluedDrawingPL I SW).arc e) = range (kArcPL I SW e).g := by
  change range ((kArcPL I SW e).g ∘ reparam I SW e) = _
  rw [range_comp,(reparam I SW e).surjective.range_eq,image_univ]

theorem gluedDrawingPL_inter (e f : KEdge) (hef : e≠f) :
    range ((gluedDrawingPL I SW).arc e) ∩ range ((gluedDrawingPL I SW).arc f) =
      vertexSite GR '' (walkVerts I SW e ∩ walkVerts I SW f) := by
  rw [gluedDrawingPL_range,gluedDrawingPL_range]
  exact (kArcPL I SW e).toWalkArc.inter_eq (kArcPL I SW f).toWalkArc (kWalk_edges I SW e f hef)

end PLDrawing

/-! ## Finite data at the crossing vertices -/

/-- The rotation at a crossing vertex: four distinct darts at the vertex, in the certificate's
successor order, with alternating colours. -/
def CrossProps (c : Nat) : Prop :=
  (row rotations c).length = 4 ∧ (row rotations c).Nodup ∧
  (∀ i < 4, lg (row rotations c) i < 1228 ∧ Planarization.tail (lg (row rotations c) i) = c ∧
    nextDart (lg (row rotations c) i) = lg (row rotations c) ((i+1)%4)) ∧
  color (lg (row rotations c) 0) = color (lg (row rotations c) 2) ∧
  color (lg (row rotations c) 1) = color (lg (row rotations c) 3) ∧
  color (lg (row rotations c) 0) ≠ color (lg (row rotations c) 1)

instance (c : Nat) : Decidable (CrossProps c) := by unfold CrossProps; infer_instance

theorem crossChunk0 : checkRange 5 76 (fun c => decide (CrossProps c)) = true := by decide
theorem crossChunk1 : checkRange 81 76 (fun c => decide (CrossProps c)) = true := by decide
theorem crossChunk2 : checkRange 157 76 (fun c => decide (CrossProps c)) = true := by decide
theorem crossChunk3 : checkRange 233 73 (fun c => decide (CrossProps c)) = true := by decide

theorem crossProps (c : Nat) (h5 : 5≤c) (h : c<306) : CrossProps c := by
  apply of_decide_eq_true
  by_cases h1 : c<81
  · exact checkRange_sound crossChunk0 (by omega) (by omega)
  by_cases h2 : c<157
  · exact checkRange_sound crossChunk1 (by omega) (by omega)
  by_cases h3 : c<233
  · exact checkRange_sound crossChunk2 (by omega) (by omega)
  · exact checkRange_sound crossChunk3 (by omega) (by omega)

def inRowCheck (d : Nat) : Bool :=
  decide (5≤Planarization.tail d → d ∈ row rotations (Planarization.tail d))

theorem inRowChunk0 : checkRange 0 307 inRowCheck = true := by decide
theorem inRowChunk1 : checkRange 307 307 inRowCheck = true := by decide
theorem inRowChunk2 : checkRange 614 307 inRowCheck = true := by decide
theorem inRowChunk3 : checkRange 921 307 inRowCheck = true := by decide

/-- Every dart at a crossing vertex appears in its rotation. -/
theorem inRow (d : Nat) (hd : d<1228) (h5 : 5≤Planarization.tail d) :
    d ∈ row rotations (Planarization.tail d) := by
  have h : inRowCheck d = true := by
    by_cases h1 : d<307
    · exact checkRange_sound inRowChunk0 (by omega) (by omega)
    by_cases h2 : d<614
    · exact checkRange_sound inRowChunk1 (by omega) (by omega)
    by_cases h3 : d<921
    · exact checkRange_sound inRowChunk2 (by omega) (by omega)
    · exact checkRange_sound inRowChunk3 (by omega) (by omega)
  exact of_decide_eq_true h h5

/-- Two different positions in the rotation of a crossing vertex with equal colours are
opposite. -/
theorem same_color_opposite (c : Nat) (h5 : 5≤c) (h : c<306) (a b : Nat) (ha : a<4)
    (hb : b<4) (hab : a≠b)
    (hc : color (lg (row rotations c) a) = color (lg (row rotations c) b)) :
    (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=1 ∧ b=3) ∨ (a=3 ∧ b=1) := by
  obtain ⟨-,-,-,c02,c13,c01⟩ := crossProps c h5 h
  interval_cases a <;> interval_cases b <;> omega

/-- Positions whose colour differs from that of position `0` are odd. -/
theorem other_color_odd (c : Nat) (h5 : 5≤c) (h : c<306) (a b : Nat) (ha : a<4) (hb : b<4)
    (hc : color (lg (row rotations c) a) ≠ color (lg (row rotations c) b)) :
    (a%2=0 ∧ b%2=1) ∨ (a%2=1 ∧ b%2=0) := by
  obtain ⟨-,-,-,c02,c13,c01⟩ := crossProps c h5 h
  interval_cases a <;> interval_cases b <;> omega

/-- Every dart colour at a crossing vertex is the colour of position `0` or of position `1`. -/
theorem color_at_cross (c : Nat) (h5 : 5≤c) (h : c<306) (a : Nat) (ha : a<4) :
    color (lg (row rotations c) a) = color (lg (row rotations c) 0) ∨
      color (lg (row rotations c) a) = color (lg (row rotations c) 1) := by
  obtain ⟨-,-,-,c02,c13,c01⟩ := crossProps c h5 h
  interval_cases a <;> simp_all

/-! ## The rotation at a crossing vertex of the glued gadget -/

def rowDart (c : Nat) (i : Fin 4) : IDart 614 := decodeNat (lg (row rotations c) i.val)

theorem rowDart_code (c : Nat) (h5 : 5≤c) (h : c<306) (i : Fin 4) :
    code (rowDart c i) = lg (row rotations c) i.val :=
  code_decode ((crossProps c h5 h).2.2.1 i.val i.isLt).1

theorem gTail_rowDart (c : Nat) (h5 : 5≤c) (h : c<306) (i : Fin 4) :
    gTail (rowDart c i) = .inl (innerV c) :=
  gTail_nonterm (by rw [rowDart_code c h5 h]; exact ((crossProps c h5 h).2.2.1 i.val i.isLt).2.1)
    (by omega)

theorem vCode_innerV (c : Nat) (h5 : 5≤c) (h : c<306) : vCode (innerV c) = c := by
  unfold vCode innerV
  simp only
  split_ifs <;> omega

/-- The crossing vertex `c` of the glued gadget has degree four. -/
noncomputable def crossDeg4 (c : Nat) (h5 : 5≤c) (h : c<306) :
    Deg4 (gluedRibbon gadgetData) (.inr (innerV c)) where
  d i := innerDart (rowDart c i)
  inj i j hij := by
    have h1 := congrArg code (innerDart_injective hij)
    rw [rowDart_code c h5 h,rowDart_code c h5 h] at h1
    obtain ⟨hlen,hnd,-⟩ := crossProps c h5 h
    rw [lg_eq_getElem _ (by omega),lg_eq_getElem _ (by omega)] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h1)
  next i := by
    change unextFun gadgetData (innerDart (rowDart c i)) = innerDart (rowDart c (i+1))
    rw [unextFun_inner gadgetData (gTail_rowDart c h5 h i)]
    congr 1
    apply code_injective
    change code (gNext (rowDart c i)) = _
    rw [gNext_code,rowDart_code c h5 h,rowDart_code c h5 h,
      ((crossProps c h5 h).2.2.1 i.val i.isLt).2.2]
    congr 1
  vert i := by
    change uvertex gadgetData (innerDart _) = _
    rw [uvertex_inner]
    rw [show gadgetData.itail (rowDart c i) = gTail (rowDart c i) from rfl,
      gTail_rowDart c h5 h]
  all a ha := by
    obtain ⟨x,rfl,hx⟩ := uvertex_inr gadgetData ha
    obtain ⟨ht,-⟩ := tail_of_gTail_inl hx
    rw [vCode_innerV c h5 h] at ht
    have hmem := inRow (code x) (code_lt x) (by omega)
    rw [ht] at hmem
    obtain ⟨j,hj,hjx⟩ := List.getElem_of_mem hmem
    have hlen := (crossProps c h5 h).1
    refine ⟨⟨j,by omega⟩,?_⟩
    congr 1
    rw [rowDart,lg_eq_getElem _ hj,hjx,decode_code]

/-- The two ports used by the colour path `s` at an interior vertex, as positions in the
rotation of the crossing vertex. -/
theorem walk_spokes (s : Fin 12) {i : Nat} (hi0 : 0 < i) (hir : i<pathLen s) :
    5≤Planarization.tail (lg (row paths s.val) i) ∧
    Planarization.tail (lg (row paths s.val) i)<306 ∧
    (gadgetWalk s).vtx i = .inr (innerV (Planarization.tail (lg (row paths s.val) i))) ∧
    ∃ a b : Nat, a<4 ∧ b<4 ∧ a≠b ∧
      color (lg (row rotations (Planarization.tail (lg (row paths s.val) i))) a) = s.val ∧
      color (lg (row rotations (Planarization.tail (lg (row paths s.val) i))) b) = s.val ∧
      (gluedRibbon gadgetData).rev ((gadgetWalk s).ds (i-1)) =
        innerDart (decodeNat (lg (row rotations (Planarization.tail (lg (row paths s.val) i))) a)) ∧
      (gadgetWalk s).ds i =
        innerDart (decodeNat
          (lg (row rotations (Planarization.tail (lg (row paths s.val) i))) b)) := by
  obtain ⟨-,-,hcol,hin,hch,-,-⟩ := pathProps s
  set p := row paths s.val with hp
  set c := Planarization.tail (lg p i) with hc
  have hlen : pathLen s = p.length := rfl
  obtain ⟨h5,h306⟩ := hin i (by omega) hi0
  refine ⟨h5,h306,gadgetWalk_vtx s hir,?_⟩
  obtain ⟨hlen4,-,hrow,-⟩ := crossProps c h5 h306
  -- the outgoing port
  have hout := (hcol i (by omega))
  have hmo := inRow (lg p i) hout.1 h5
  rw [← hc] at hmo
  obtain ⟨b,hb,hbx⟩ := List.getElem_of_mem hmo
  -- the incoming port
  have hprev := hcol (i-1) (by omega)
  have hrevlt : Planarization.rev (lg p (i-1)) < 1228 := by
    have := (dp (decodeNat (lg p (i-1)))).2.1
    rwa [code_decode hprev.1] at this
  have hheadeq : Planarization.tail (Planarization.rev (lg p (i-1))) = c := by
    have := hch (i-1) (by omega) (by omega)
    rw [show i-1+1 = i by omega] at this
    exact this
  have hmi := inRow _ hrevlt (by rw [hheadeq]; exact h5)
  rw [hheadeq] at hmi
  obtain ⟨a,ha,hax⟩ := List.getElem_of_mem hmi
  have hdr : (gluedRibbon gadgetData).rev ((gadgetWalk s).ds (i-1)) =
      innerDart (decodeNat (Planarization.rev (lg p (i-1)))) := by
    change innerDart ((pathDart s (i-1)).1,!(pathDart s (i-1)).2) = _
    congr 1
    rw [← decode_code ((pathDart s (i-1)).1,!(pathDart s (i-1)).2),code_flip,
      pathDart_code s (by omega)]
  have hds : (gadgetWalk s).ds i = innerDart (decodeNat (lg p i)) := rfl
  refine ⟨a,b,by omega,by omega,?_,?_,?_,?_,?_⟩
  · intro hab
    subst hab
    have h1 : Planarization.rev (lg p (i-1)) = lg p i := by rw [← hax,← hbx]
    have h2 := rev_ne_next (w := gadgetWalk s) (gadgetWalks.simple s) hi0 hir
    apply h2
    rw [hdr,hds,h1]
  · rw [lg_eq_getElem (row rotations c) (i := a) (by omega),hax]
    unfold color; rw [rev_div2]; exact hprev.2
  · rw [lg_eq_getElem (row rotations c) (i := b) (by omega),hbx]; exact hout.2
  · rw [hdr,lg_eq_getElem (row rotations c) (i := a) (by omega),hax]
  · rw [hds,lg_eq_getElem (row rotations c) (i := b) (by omega),hbx]

end HananiTutteGenusThree.Upper
