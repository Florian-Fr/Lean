import HananiTutteGenusThree.UpperGrid

/-!
# Face labels of the glued rotation system

Every grid dart is labelled by the region to its right: a unit square of the grid outside the
holes, the outer face, or — for the darts along the two hole boundaries — the inner face into
which that boundary segment is spliced. The boundary of each hole is cut by its six ports into
six segments; the segment leaving the port of slot `s` is spliced into the inner face of the
dart `term (nextSlot s)`. Inner darts keep their inner face labels. This module proves that the
labels are invariant under the face permutation `d ↦ next (rev d)`.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Equiv Equiv.Perm

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The eighteen unit cells inside the two rectangular holes. -/
def HoleCell (c : Cell) : Prop := (c.1.val=100 ∨ c.1.val=899) ∧ 479≤c.2.val ∧ c.2.val≤487
instance (c : Cell) : Decidable (HoleCell c) := by unfold HoleCell; infer_instance

/-- Faces of the glued rotation system: the grid squares outside the holes, the outer face, and
the faces of the inner rotation system. -/
abbrev UFace (nf : Nat) := {c : Cell // ¬ HoleCell c} ⊕ Unit ⊕ Fin nf

/-- The unit cell in quadrant `a` at a grid vertex (`0 = NE, 1 = NW, 2 = SW, 3 = SE`). -/
def quadCell (p : Coord) : Fin 4 → Option Cell :=
  ![if h : p.1.val<1000 ∧ p.2.val<1000 then some (⟨p.1.val,h.1⟩,⟨p.2.val,h.2⟩) else none,
    if h : 0<p.1.val ∧ p.2.val<1000 then
      some (⟨p.1.val-1,by have := p.1.isLt; omega⟩,⟨p.2.val,h.2⟩) else none,
    if h : 0<p.1.val ∧ 0<p.2.val then
      some (⟨p.1.val-1,by have := p.1.isLt; omega⟩,⟨p.2.val-1,by have := p.2.isLt; omega⟩)
      else none,
    if h : p.1.val<1000 ∧ 0<p.2.val then
      some (⟨p.1.val,h.1⟩,⟨p.2.val-1,by have := p.2.isLt; omega⟩) else none]

/-- The slot whose following boundary segment contains a given corner of a hole cell, seen from
a vertex with first coordinate `qx`. -/
def holeSlot (qx : Nat) (c : Cell) : Fin 12 :=
  if c.1.val=100 then (if qx=101 ∧ 481≤c.2.val ∧ c.2.val≤485 then slotL c.2.val else 0)
  else (if qx=899 ∧ 481≤c.2.val ∧ c.2.val≤485 then slotR (c.2.val+1) else 2)

variable {m k nf : Nat} (I : InnerData m k nf)

def cellLabel (qx : Nat) : Option Cell → UFace nf
  | none => .inr (.inl ())
  | some c => if h : HoleCell c then .inr (.inr (I.iface (I.term (holeSlot qx c)))) else .inl ⟨c,h⟩

/-- The label of the corner in quadrant `a` at grid vertex `p`. -/
def cornerLabel (p : Coord) (a : Fin 4) : UFace nf := cellLabel I p.1.val (quadCell p a)

/-- The face label of a dart. -/
def uface : UDart m → UFace nf
  | (.inl h,false) => cornerLabel I (low h.1.1,h.1.2) 3
  | (.inl h,true) => cornerLabel I (high h.1.1,h.1.2) 1
  | (.inr (.inl v),false) => cornerLabel I (v.1,low v.2) 0
  | (.inr (.inl v),true) => cornerLabel I (v.1,high v.2) 2
  | (.inr (.inr e),b) => .inr (.inr (I.iface (e,b)))

theorem uface_inner (c : IDart m) : uface I (innerDart c) = .inr (.inr (I.iface c)) := by
  rcases c with ⟨e,b⟩; rfl

theorem cellLabel_hole {qx qx' : Nat} {c c' : Cell} (hc : HoleCell c) (hc' : HoleCell c')
    (h : holeSlot qx c = holeSlot qx' c') :
    cellLabel I qx (some c) = cellLabel I qx' (some c') := by
  simp [cellLabel,hc,hc',h]

theorem cellLabel_same {qx qx' : Nat} (c : Cell)
    (h : HoleCell c → holeSlot qx c = holeSlot qx' c) :
    cellLabel I qx (some c) = cellLabel I qx' (some c) := by
  by_cases hc : HoleCell c
  · exact cellLabel_hole I hc hc (h hc)
  · simp [cellLabel,hc]

/-! ## The two port identities -/

/-- At a port, the corner before the slot carries the face of the terminal dart, and the corner
after it carries the face of the next terminal dart. -/
theorem port_corners (s : Fin 12) :
    cornerLabel I (port s) (slotDir s - 1) = .inr (.inr (I.iface (I.term s))) ∧
    cornerLabel I (port s) (slotDir s) = .inr (.inr (I.iface (I.term (nextSlot s)))) := by
  fin_cases s <;> exact ⟨rfl,rfl⟩

theorem port_nextDir (s : Fin 12) : nextDir (pres (port s)) (slotDir s) = slotDir s + 1 := by
  revert s; decide

/-! ## Local label identities -/

theorem quadCell0 (x y : Nat) (hx : x<1001) (hy : y<1001) :
    quadCell (⟨x,hx⟩,⟨y,hy⟩) 0 =
      if h : x<1000 ∧ y<1000 then some (⟨x,h.1⟩,⟨y,h.2⟩) else none := rfl
theorem quadCell1 (x y : Nat) (hx : x<1001) (hy : y<1001) :
    quadCell (⟨x,hx⟩,⟨y,hy⟩) 1 =
      if h : 0<x ∧ y<1000 then some (⟨x-1,by omega⟩,⟨y,h.2⟩) else none := rfl
theorem quadCell2 (x y : Nat) (hx : x<1001) (hy : y<1001) :
    quadCell (⟨x,hx⟩,⟨y,hy⟩) 2 =
      if h : 0<x ∧ 0<y then some (⟨x-1,by omega⟩,⟨y-1,by omega⟩) else none := rfl
theorem quadCell3 (x y : Nat) (hx : x<1001) (hy : y<1001) :
    quadCell (⟨x,hx⟩,⟨y,hy⟩) 3 =
      if h : x<1000 ∧ 0<y then some (⟨x,h.1⟩,⟨y-1,by omega⟩) else none := rfl

theorem hole_mk {a b : Nat} (ha : a<1000) (hb : b<1000) (h : (a=100 ∨ a=899) ∧ 479≤b ∧ b≤487) :
    HoleCell (⟨a,ha⟩,⟨b,hb⟩) := h

theorem holeSlot_mk (qx a b : Nat) (ha : a<1000) (hb : b<1000) :
    holeSlot qx (⟨a,ha⟩,⟨b,hb⟩) =
      if a=100 then (if qx=101 ∧ 481≤b ∧ b≤485 then slotL b else 0)
      else (if qx=899 ∧ 481≤b ∧ b≤485 then slotR (b+1) else 2) := rfl

theorem corner_absent0 (q : Coord) (ha : pres q 1 = false) :
    cornerLabel I q 0 = cornerLabel I q 1 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := q
  change decide (y<1000) = false at ha
  simp only [decide_eq_false_iff_not] at ha
  unfold cornerLabel
  rw [quadCell0,quadCell1,dite_eq_right (by omega),dite_eq_right (by omega)]

theorem corner_absent1 (q : Coord) (ha : pres q 2 = false) :
    cornerLabel I q 1 = cornerLabel I q 2 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := q
  change decide ((0<x ∧ hPres (x-1) y) ∨ leftPort (⟨x,hx⟩,⟨y,hy⟩)) = false at ha
  simp only [decide_eq_false_iff_not] at ha
  unfold hPres rem leftPort at ha
  simp only at ha
  unfold cornerLabel
  rw [quadCell1,quadCell2]
  by_cases hx0 : x=0
  · rw [dite_eq_right (by omega),dite_eq_right (by omega)]
  · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    apply cellLabel_hole
    · exact hole_mk _ _ (by omega)
    · exact hole_mk _ _ (by omega)
    · dsimp only
      rw [holeSlot_mk,holeSlot_mk]
      split_ifs <;> first | rfl | omega

theorem corner_absent2 (q : Coord) (ha : pres q 3 = false) :
    cornerLabel I q 2 = cornerLabel I q 3 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := q
  change decide (0<y) = false at ha
  simp only [decide_eq_false_iff_not] at ha
  unfold cornerLabel
  rw [quadCell2,quadCell3,dite_eq_right (by omega),dite_eq_right (by omega)]

theorem corner_absent3 (q : Coord) (ha : pres q 0 = false) :
    cornerLabel I q 3 = cornerLabel I q 0 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := q
  change decide (hPres x y ∨ rightPort (⟨x,hx⟩,⟨y,hy⟩)) = false at ha
  simp only [decide_eq_false_iff_not] at ha
  unfold hPres rem rightPort at ha
  simp only at ha
  unfold cornerLabel
  rw [quadCell3,quadCell0]
  by_cases hx0 : x=1000
  · rw [dite_eq_right (by omega),dite_eq_right (by omega)]
  · by_cases hy0 : y=0
    · omega
    by_cases hy1 : y=1000
    · omega
    rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    apply cellLabel_hole
    · exact hole_mk _ _ (by omega)
    · exact hole_mk _ _ (by omega)
    · dsimp only
      rw [holeSlot_mk,holeSlot_mk]
      split_ifs <;> first | rfl | omega

/-- The label is constant across an absent direction. -/
theorem corner_absent (q : Coord) (a : Fin 4) :
    pres q (a+1) = false → cornerLabel I q a = cornerLabel I q (a+1) := by
  fin_cases a
  · exact corner_absent0 I q
  · exact corner_absent1 I q
  · exact corner_absent2 I q
  · exact corner_absent3 I q

/-- The label of a grid dart is the corner just before its direction. -/
theorem uface_grid {d : UDart m} (hd : IsGrid d) {p : Coord} {j : Fin 4}
    (h : pos I d = some (p,j)) : uface I d = cornerLabel I p (j-1) := by
  obtain ⟨e,b⟩ := d
  rcases hd with ⟨a,ha⟩|⟨a,ha⟩ <;> change e = _ at ha <;> subst ha <;> cases b <;>
    simp only [pos,Option.some.injEq,Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl

theorem isGrid_gridOcc (p : Coord) (j : Fin 4) : IsGrid (gridOcc (m:=m) p j) := by
  fin_cases j
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

/-- The label of the occupant of a present direction is the corner before it. -/
theorem uface_occ {p : Coord} {j : Fin 4} (hp : pres p j = true) :
    uface I (occ I p j) = cornerLabel I p (j-1) := by
  have hpos := pos_occ I hp
  unfold occ at hpos ⊢
  split_ifs with hs
  · obtain ⟨h1,h2⟩ := isSlot_eq hs
    rw [uface_inner]
    have h := (port_corners I (slotOf p)).1
    rw [h1,h2] at h
    exact h.symm
  · rw [ite_eq_right hs] at hpos
    exact uface_grid I (isGrid_gridOcc p j) hpos

/-- The face label of the successor of a dart pointing from `q` in direction `a`. -/
theorem uface_after (q : Coord) (a : Fin 4) (ha : pres q a = true) :
    uface I (unext I (occ I q a)) = cornerLabel I q a := by
  rw [unext_apply,unextFun_occ I ha,uface_occ I (nextDir_pres _ _ ha)]
  exact corner_nextDir (pres q) (cornerLabel I q) (corner_absent I q) a

theorem rev_pos_eq (d' : UDart m) (q : Coord) (a : Fin 4) (hq : pos I d' = some (q,a)) :
    pres q a = true ∧ d' = occ I q a :=
  ⟨(occ_pos I hq).2,(occ_pos I hq).1.symm⟩

/-- Reversal of a grid dart: its position and the face label carried over. -/
theorem grid_rev (d : UDart m) (hd : IsGrid d) :
    ∃ q a, pres q a = true ∧ urev d = occ I q a ∧ uface I d = cornerLabel I q a := by
  suffices h : ∃ q a, pos I (urev d) = some (q,a) ∧ uface I d = cornerLabel I q a by
    obtain ⟨q,a,hq,hf⟩ := h
    exact ⟨q,a,(occ_pos I hq).2,(occ_pos I hq).1.symm,hf⟩
  obtain ⟨e,b⟩ := d
  rcases hd with ⟨a,ha⟩|⟨a,ha⟩ <;> change e = _ at ha <;> subst ha
  · obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,hr⟩ := a
    have hr' : ¬ rem x y := hr
    unfold rem at hr'
    cases b
    · refine ⟨(⟨x+1,by omega⟩,⟨y,hy⟩),2,rfl,?_⟩
      change cellLabel I x (quadCell (⟨x,by omega⟩,⟨y,hy⟩) 3) =
        cellLabel I (x+1) (quadCell (⟨x+1,by omega⟩,⟨y,hy⟩) 2)
      rw [quadCell3,quadCell2]
      by_cases hy0 : 0<y
      · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
        apply cellLabel_same
        intro hc
        have hc' := hc
        unfold HoleCell at hc'
        simp only at hc'
        rw [holeSlot_mk,holeSlot_mk]
        split_ifs <;> first | rfl | omega
      · rw [dite_eq_right (by omega),dite_eq_right (by omega)]; rfl
    · refine ⟨(⟨x,by omega⟩,⟨y,hy⟩),0,rfl,?_⟩
      change cellLabel I (x+1) (quadCell (⟨x+1,by omega⟩,⟨y,hy⟩) 1) =
        cellLabel I x (quadCell (⟨x,by omega⟩,⟨y,hy⟩) 0)
      rw [quadCell1,quadCell0]
      by_cases hy0 : y<1000
      · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
        apply cellLabel_same
        intro hc
        have hc' := hc
        unfold HoleCell at hc'
        simp only at hc'
        rw [holeSlot_mk,holeSlot_mk]
        split_ifs <;> first | rfl | omega
      · rw [dite_eq_right (by omega),dite_eq_right (by omega)]; rfl
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := a
    cases b
    · refine ⟨(⟨x,hx⟩,⟨y+1,by omega⟩),3,rfl,?_⟩
      change cellLabel I x (quadCell (⟨x,hx⟩,⟨y,by omega⟩) 0) =
        cellLabel I x (quadCell (⟨x,hx⟩,⟨y+1,by omega⟩) 3)
      rw [quadCell0,quadCell3]
      by_cases hx0 : x<1000
      · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
        simp only [Nat.add_sub_cancel]
      · rw [dite_eq_right (by omega),dite_eq_right (by omega)]
    · refine ⟨(⟨x,hx⟩,⟨y,by omega⟩),1,rfl,?_⟩
      change cellLabel I x (quadCell (⟨x,hx⟩,⟨y+1,by omega⟩) 2) =
        cellLabel I x (quadCell (⟨x,hx⟩,⟨y,by omega⟩) 1)
      rw [quadCell2,quadCell1]
      by_cases hx0 : 0<x
      · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
        simp only [Nat.add_sub_cancel]
      · rw [dite_eq_right (by omega),dite_eq_right (by omega)]

theorem isGrid_or_inner (d : UDart m) : IsGrid d ∨ ∃ c, d = innerDart c := by
  obtain ⟨(e|e|e),b⟩ := d
  · exact .inl (Or.inl ⟨e,rfl⟩)
  · exact .inl (Or.inr ⟨e,rfl⟩)
  · exact .inr ⟨(e,b),rfl⟩

/-- Face labels are invariant under the face permutation. -/
theorem uface_next_rev (d : UDart m) : uface I (unext I (urev d)) = uface I d := by
  rcases isGrid_or_inner d with hd|⟨c,rfl⟩
  · obtain ⟨q,a,ha,hr,hf⟩ := grid_rev I d hd
    rw [hr,uface_after I q a ha,hf]
  · have hrev : urev (innerDart c) = innerDart (c.1,!c.2) := rfl
    rw [hrev,uface_inner]
    rcases ht : I.itail (c.1,!c.2) with v|s
    · rw [unext_apply,unextFun_inner I ht,uface_inner]
      have h := I.face_step c
      simp only [innerFaceNext,ht] at h
      rw [h]
    · have hterm := I.tail_term _ _ ht
      rw [hterm]
      have hpos := pos_inner_term I s
      obtain ⟨_,hp⟩ := occ_pos I hpos
      rw [unext_apply,unextFun_pos I hpos,port_nextDir]
      have hp' : pres (port s) (slotDir s + 1) = true := by
        rw [← port_nextDir]; exact nextDir_pres _ _ hp
      rw [uface_occ I hp',add_sub_cancel_right,(port_corners I s).2]
      have h := I.face_step c
      simp only [innerFaceNext,ht] at h
      rw [h]

end HananiTutteGenusThree.Upper
