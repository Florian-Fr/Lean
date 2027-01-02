import HananiTutteGenusThree.UpperCycles
import HananiTutteGenusThree.GridGraph

/-!
# The annular grid with an inner rotation system glued into its two holes

The grid `G` of the manuscript lies in `[0,1000]²` with the sixteen rungs of the two
rectangular holes removed. We glue into the two holes an arbitrary finite *inner rotation
system*: a multigraph whose darts at the two terminal vertices `P`, `Q` are identified with the
twelve marked ports of the holes. Port `s` receives the inner dart `term s` in the compass
direction facing its hole (west at the left hole, east at the right hole).

Grid darts are described by their tail and compass direction (`0 = E, 1 = N, 2 = W, 3 = S`),
and the rotation at a grid vertex is the counterclockwise compass order of the present
directions. Inner darts rotate according to the inner data. This module defines the resulting
rotation permutation and proves its vertex cycles.

For twelve inner edges with the inner non-terminal vertices `U₀, U₁, U₂`, the dart, edge and
vertex types coincide with those of the explicit graph `K` (`Grid.Dart`, `Grid.KEdge`,
`Grid.KVertex`).
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Grid HananiTutteGenusThree.Ribbon Equiv Equiv.Perm

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

abbrev IDart (m : Nat) := Fin m × Bool
abbrev UEdge (m : Nat) := HEdge ⊕ VEdge ⊕ Fin m
abbrev UDart (m : Nat) := UEdge m × Bool
abbrev UVertex (k : Nat) := Coord ⊕ Fin k

/-- Direct decidable-equality instances (instance search does not find the composite ones
inside the ribbon point type). -/
instance udartDecEq (m : Nat) : DecidableEq (UDart m) := fun a b => instDecidableEqProd a b
instance uedgeDecEq (m : Nat) : DecidableEq (UEdge m) := fun a b => instDecidableEqSum a b
instance uvertexDecEq (k : Nat) : DecidableEq (UVertex k) := fun a b => instDecidableEqSum a b

/-! ## Coordinates of holes and ports -/

/-- The rung from `(x,y)` to `(x+1,y)` is removed. -/
def rem (x y : Nat) : Prop := (x=100 ∨ x=899) ∧ 480≤y ∧ y≤487
instance (x y : Nat) : Decidable (rem x y) := by unfold rem; infer_instance

/-- The horizontal edge from `(x,y)` to `(x+1,y)` exists. -/
def hPres (x y : Nat) : Prop := x<1000 ∧ ¬ rem x y
instance (x y : Nat) : Decidable (hPres x y) := by unfold hPres; infer_instance

def leftPort (p : Coord) : Prop := p.1.val=101 ∧ 481≤p.2.val ∧ p.2.val≤486
def rightPort (p : Coord) : Prop := p.1.val=899 ∧ 481≤p.2.val ∧ p.2.val≤486
instance (p : Coord) : Decidable (leftPort p) := by unfold leftPort; infer_instance
instance (p : Coord) : Decidable (rightPort p) := by unfold rightPort; infer_instance

/-- The slot of the left port at height `y`. -/
def slotL (y : Nat) : Fin 12 :=
  if 484≤y then ⟨4*((486-y)%3),by omega⟩ else ⟨4*((483-y)%3)+1,by omega⟩
/-- The slot of the right port at height `y`. -/
def slotR (y : Nat) : Fin 12 :=
  if y≤483 then ⟨4*((y-481)%3)+2,by omega⟩ else ⟨4*((y-484)%3)+3,by omega⟩
def slotOf (p : Coord) : Fin 12 := if p.1.val=101 then slotL p.2.val else slotR p.2.val

/-- Compass direction of the inner dart at a port: west at the left hole, east at the right. -/
def slotDir (s : Fin 12) : Fin 4 := if s.val%4<2 then 2 else 0

/-- The cyclic successor of a terminal slot in the rotations `R(P)=(a₀,a₁,a₂,b₀,b₁,b₂)` and
`R(Q)=(c₀,c₁,c₂,d₀,d₁,d₂)`; slot `4i+k` is `a_i, b_i, c_i, d_i` for `k=0,1,2,3`. -/
def nextSlot (s : Fin 12) : Fin 12 := ![4,5,6,7,8,9,10,11,1,0,3,2] s

def IsSlot (p : Coord) (j : Fin 4) : Prop := (leftPort p ∧ j=2) ∨ (rightPort p ∧ j=0)
instance (p : Coord) (j : Fin 4) : Decidable (IsSlot p j) := by unfold IsSlot; infer_instance

theorem slotOf_port (s : Fin 12) : slotOf (port s) = s := by
  revert s; decide

theorem port_cases (s : Fin 12) :
    (s.val%4<2 ∧ leftPort (port s)) ∨ (2≤s.val%4 ∧ rightPort (port s)) := by
  revert s; decide

theorem leftPort_eq (p : Coord) (h : leftPort p) : port (slotOf p) = p ∧ slotDir (slotOf p)=2 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  obtain ⟨h1,h2,h3⟩ := h
  simp only at h1 h2 h3
  subst h1
  interval_cases y <;> decide +revert

theorem rightPort_eq (p : Coord) (h : rightPort p) :
    port (slotOf p) = p ∧ slotDir (slotOf p)=0 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  obtain ⟨h1,h2,h3⟩ := h
  simp only at h1 h2 h3
  subst h1
  interval_cases y <;> decide +revert

theorem isSlot_port (s : Fin 12) (j : Fin 4) : IsSlot (port s) j ↔ j = slotDir s := by
  revert s j; decide

theorem isSlot_eq {p : Coord} {j : Fin 4} (h : IsSlot p j) :
    port (slotOf p) = p ∧ slotDir (slotOf p) = j := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact leftPort_eq p h
  · exact rightPort_eq p h

/-! ## Present directions and grid darts -/

/-- The compass directions present at a grid vertex, including the inner slot at a port. -/
def pres (p : Coord) : Fin 4 → Bool :=
  ![decide (hPres p.1.val p.2.val ∨ rightPort p), decide (p.2.val<1000),
    decide ((0<p.1.val ∧ hPres (p.1.val-1) p.2.val) ∨ leftPort p), decide (0<p.2.val)]

@[simp] theorem pres0 (p : Coord) : pres p 0 = decide (hPres p.1.val p.2.val ∨ rightPort p) := rfl
@[simp] theorem pres1 (p : Coord) : pres p 1 = decide (p.2.val<1000) := rfl
@[simp] theorem pres2 (p : Coord) :
    pres p 2 = decide ((0<p.1.val ∧ hPres (p.1.val-1) p.2.val) ∨ leftPort p) := rfl
@[simp] theorem pres3 (p : Coord) : pres p 3 = decide (0<p.2.val) := rfl

def hEdgeAt (x y : Nat) : HEdge :=
  if h : x<1000 ∧ y<1001 ∧ ¬ rem x y then ⟨(⟨x,h.1⟩,⟨y,h.2.1⟩),h.2.2⟩ else ⟨(0,0),by decide⟩

def vEdgeAt (x y : Nat) : VEdge :=
  (⟨x%1001,Nat.mod_lt _ (by decide)⟩,⟨y%1000,Nat.mod_lt _ (by decide)⟩)

/-- The grid dart leaving `p` in direction `j` (meaningful when that edge exists). -/
def gridOcc {m : Nat} (p : Coord) : Fin 4 → UDart m :=
  ![(.inl (hEdgeAt p.1.val p.2.val),false), (.inr (.inl (vEdgeAt p.1.val p.2.val)),false),
    (.inl (hEdgeAt (p.1.val-1) p.2.val),true), (.inr (.inl (vEdgeAt p.1.val (p.2.val-1))),true)]

/-- The neighbouring grid vertex in direction `j`. -/
def nbr (p : Coord) : Fin 4 → Coord :=
  ![(⟨(p.1.val+1)%1001,Nat.mod_lt _ (by decide)⟩,p.2),
    (p.1,⟨(p.2.val+1)%1001,Nat.mod_lt _ (by decide)⟩),
    (⟨p.1.val-1,by omega⟩,p.2), (p.1,⟨p.2.val-1,by omega⟩)]

def innerDart {m : Nat} (c : IDart m) : UDart m := (.inr (.inr c.1),c.2)

theorem innerDart_injective {m : Nat} : Function.Injective (innerDart (m:=m)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [innerDart] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

/-- The inner face successor: after an inner dart entering a terminal slot `s`, the face
continues along the next terminal slot. -/
def innerFaceNext {m k : Nat} (itail : IDart m → Fin k ⊕ Fin 12) (inext : IDart m → IDart m)
    (term : Fin 12 → IDart m) (c : IDart m) : IDart m :=
  match itail (c.1,!c.2) with
  | .inr s => term (nextSlot s)
  | .inl _ => inext (c.1,!c.2)

/-- A finite inner rotation system with two terminal vertices whose twelve darts are labelled by
the port slots, in the terminal rotations `R(P)` and `R(Q)`. Inner darts are pairs of an inner
edge and a side; reversing a dart flips the side. `itail` gives the tail, either a non-terminal
inner vertex or a terminal slot. -/
structure InnerData (m k nf : Nat) where
  itail : IDart m → Fin k ⊕ Fin 12
  inext : IDart m → IDart m
  iprev : IDart m → IDart m
  term : Fin 12 → IDart m
  iface : IDart m → Fin nf
  term_tail : ∀ s, itail (term s) = .inr s
  tail_term : ∀ c s, itail c = .inr s → c = term s
  rev_tail : ∀ c : IDart m, itail (c.1,!c.2) ≠ itail c
  next_tail : ∀ c v, itail c = .inl v → itail (inext c) = .inl v
  prev_tail : ∀ c v, itail c = .inl v → itail (iprev c) = .inl v
  next_prev : ∀ c v, itail c = .inl v → inext (iprev c) = c
  prev_next : ∀ c v, itail c = .inl v → iprev (inext c) = c
  next_ne : ∀ c v, itail c = .inl v → inext c ≠ c
  vertex_reach : ∀ v : Fin k, ∃ b, itail b = .inl v ∧
    ∀ c, itail c = .inl v → ∃ i, inext^[i] b = c
  face_step : ∀ c, iface (innerFaceNext itail inext term c) = iface c
  face_reach : ∀ f : Fin nf, ∃ b, iface b = f ∧
    ∀ c, iface c = f → ∃ i, (innerFaceNext itail inext term)^[i] b = c
  connect : ∃ depth : Fin k → Nat, ∀ v, ∃ c, itail c = .inl v ∧
    ∀ w, itail (c.1,!c.2) = .inl w → depth w < depth v

variable {m k nf : Nat} (I : InnerData m k nf)

namespace InnerData

def phi : IDart m → IDart m := innerFaceNext I.itail I.inext I.term

end InnerData

/-- The grid position of a dart: its tail and compass direction, for grid darts and for the
terminal inner darts at their ports. Non-terminal inner darts have no grid position. -/
def pos : UDart m → Option (Coord × Fin 4)
  | (.inl h,false) => some ((low h.1.1,h.1.2),0)
  | (.inl h,true) => some ((high h.1.1,h.1.2),2)
  | (.inr (.inl v),false) => some ((v.1,low v.2),1)
  | (.inr (.inl v),true) => some ((v.1,high v.2),3)
  | (.inr (.inr e),b) => match I.itail (e,b) with
    | .inr s => some (port s,slotDir s)
    | .inl _ => none

/-- The occupant of direction `j` at grid vertex `p`. -/
def occ (p : Coord) (j : Fin 4) : UDart m :=
  if IsSlot p j then innerDart (I.term (slotOf p)) else gridOcc p j

/-- The tail vertex of a dart in the glued graph. -/
def uvertex : UDart m → UVertex k
  | (.inl h,false) => .inl (low h.1.1,h.1.2)
  | (.inl h,true) => .inl (high h.1.1,h.1.2)
  | (.inr (.inl v),false) => .inl (v.1,low v.2)
  | (.inr (.inl v),true) => .inl (v.1,high v.2)
  | (.inr (.inr e),b) => match I.itail (e,b) with
    | .inr s => .inl (port s)
    | .inl v => .inr v

/-- Grid darts (as opposed to inner darts). -/
abbrev IsGrid (d : UDart m) : Prop := (∃ a, d.1 = .inl a) ∨ ∃ b, d.1 = .inr (.inl b)

theorem pos_inner (c : IDart m) :
    pos I (innerDart c) = match I.itail c with
      | .inr s => some (port s,slotDir s)
      | .inl _ => none := by
  rcases c with ⟨e,b⟩
  rfl

theorem pos_inner_term (s : Fin 12) :
    pos I (innerDart (I.term s)) = some (port s,slotDir s) := by
  rw [pos_inner,I.term_tail]

theorem pos_inner_nonterm {c : IDart m} {v : Fin k} (h : I.itail c = .inl v) :
    pos I (innerDart c) = none := by
  rw [pos_inner,h]

theorem uvertex_inner (c : IDart m) :
    uvertex I (innerDart c) = match I.itail c with
      | .inr s => .inl (port s)
      | .inl v => .inr v := by
  rcases c with ⟨e,b⟩
  rfl

theorem pos_none {d : UDart m} (h : pos I d = none) :
    ∃ c v, d = innerDart c ∧ I.itail c = .inl v := by
  rcases d with ⟨(e|e|e),b⟩
  · cases b <;> simp [pos] at h
  · cases b <;> simp [pos] at h
  · refine ⟨(e,b),?_⟩
    have h' := h
    rw [show ((Sum.inr (Sum.inr e),b) : UDart m) = innerDart (e,b) from rfl,pos_inner] at h'
    rcases ht : I.itail (e,b) with v|s
    · exact ⟨v,rfl,rfl⟩
    · rw [ht] at h'
      simp at h'

theorem uvertex_of_pos {d : UDart m} {p : Coord} {j : Fin 4} (h : pos I d = some (p,j)) :
    uvertex I d = .inl p := by
  rcases d with ⟨(e|e|e),b⟩
  · cases b <;> simp [pos] at h <;> simp [uvertex,← h.1]
  · cases b <;> simp [pos] at h <;> simp [uvertex,← h.1]
  · have h' := h
    rw [show ((Sum.inr (Sum.inr e),b) : UDart m) = innerDart (e,b) from rfl,pos_inner] at h'
    rw [show ((Sum.inr (Sum.inr e),b) : UDart m) = innerDart (e,b) from rfl,uvertex_inner]
    rcases ht : I.itail (e,b) with v|s
    · rw [ht] at h'; simp at h'
    · rw [ht] at h'
      simp only [Option.some.injEq,Prod.mk.injEq] at h'
      simp [h'.1]

theorem uvertex_inl {d : UDart m} {p : Coord} (h : uvertex I d = .inl p) :
    ∃ j, pos I d = some (p,j) := by
  rcases hp : pos I d with _|⟨q,j⟩
  · obtain ⟨c,v,rfl,hc⟩ := pos_none I hp
    rw [uvertex_inner,hc] at h
    simp at h
  · rw [uvertex_of_pos I hp] at h
    simp only [Sum.inl.injEq] at h
    subst h
    exact ⟨j,rfl⟩

theorem uvertex_inr {d : UDart m} {v : Fin k} (h : uvertex I d = .inr v) :
    ∃ c, d = innerDart c ∧ I.itail c = .inl v := by
  rcases hp : pos I d with _|⟨q,j⟩
  · obtain ⟨c,w,rfl,hc⟩ := pos_none I hp
    rw [uvertex_inner,hc] at h
    simp only [Sum.inr.injEq] at h
    subst h
    exact ⟨c,rfl,hc⟩
  · rw [uvertex_of_pos I hp] at h
    simp at h

/-- A present direction is occupied by a dart with exactly that grid position. -/
theorem pos_occ {p : Coord} {j : Fin 4} (hp : pres p j = true) :
    pos I (occ I p j) = some (p,j) := by
  unfold occ
  split_ifs with hs
  · obtain ⟨h1,h2⟩ := isSlot_eq hs
    rw [pos_inner_term,h1,h2]
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
    fin_cases j
    · change decide (hPres x y ∨ rightPort (⟨x,hx⟩,⟨y,hy⟩)) = true at hp
      have hnr : ¬ rightPort (⟨x,hx⟩,⟨y,hy⟩) := fun h => hs (.inr ⟨h,rfl⟩)
      have hh : hPres x y := by simp only [decide_eq_true_eq] at hp; tauto
      have hh' : x<1000 ∧ y<1001 ∧ ¬ rem x y := ⟨hh.1,hy,hh.2⟩
      simp [gridOcc,hEdgeAt,hh',pos,low]
    · change decide (y<1000) = true at hp
      simp only [decide_eq_true_eq] at hp
      simp [gridOcc,vEdgeAt,pos,low,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hp]
    · change decide ((0<x ∧ hPres (x-1) y) ∨ leftPort (⟨x,hx⟩,⟨y,hy⟩)) = true at hp
      have hnl : ¬ leftPort (⟨x,hx⟩,⟨y,hy⟩) := fun h => hs (.inl ⟨h,rfl⟩)
      have hh : 0<x ∧ hPres (x-1) y := by simp only [decide_eq_true_eq] at hp; tauto
      have hh' : x-1<1000 ∧ y<1001 ∧ ¬ rem (x-1) y := ⟨hh.2.1,hy,hh.2.2⟩
      simp [gridOcc,hEdgeAt,hh',pos,high]
      omega
    · change decide (0<y) = true at hp
      simp only [decide_eq_true_eq] at hp
      simp [gridOcc,vEdgeAt,pos,high,Nat.mod_eq_of_lt hx]
      omega

/-- Conversely every dart with a grid position is the occupant of that present direction. -/
theorem occ_pos {d : UDart m} {p : Coord} {j : Fin 4} (h : pos I d = some (p,j)) :
    occ I p j = d ∧ pres p j = true := by
  rcases d with ⟨(e|e|e),b⟩
  · obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,he⟩ := e
    have hr : ¬ rem x y := he
    cases b <;> simp [pos,low,high] at h <;> obtain ⟨rfl,rfl⟩ := h
    · have hs : ¬ IsSlot (⟨x,by omega⟩,⟨y,hy⟩) 0 := by
        simp only [IsSlot,rightPort,leftPort]; unfold rem at hr; omega
      have hh : x<1000 ∧ y<1001 ∧ ¬ rem x y := ⟨hx,hy,hr⟩
      refine ⟨?_,?_⟩
      · simp [occ,hs,gridOcc,hEdgeAt,hh]
      · simp [hPres,hx,hr]
    · have hs : ¬ IsSlot (⟨x+1,by omega⟩,⟨y,hy⟩) 2 := by
        simp only [IsSlot,rightPort,leftPort]; unfold rem at hr; omega
      have hh : x<1000 ∧ y<1001 ∧ ¬ rem x y := ⟨hx,hy,hr⟩
      refine ⟨?_,?_⟩
      · simp [occ,hs,gridOcc,hEdgeAt,hh]
      · simp [hPres,hx,hr]
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := e
    cases b <;> simp [pos,low,high] at h <;> obtain ⟨rfl,rfl⟩ := h
    · have hs : ¬ IsSlot (⟨x,hx⟩,⟨y,by omega⟩) 1 := by simp [IsSlot]
      refine ⟨?_,?_⟩
      · simp [occ,hs,gridOcc,vEdgeAt,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
      · simp [hy]
    · have hs : ¬ IsSlot (⟨x,hx⟩,⟨y+1,by omega⟩) 3 := by simp [IsSlot]
      refine ⟨?_,?_⟩
      · simp [occ,hs,gridOcc,vEdgeAt,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
      · simp
  · have h' := h
    rw [show ((Sum.inr (Sum.inr e),b) : UDart m) = innerDart (e,b) from rfl,pos_inner] at h'
    rcases ht : I.itail (e,b) with v|s
    · rw [ht] at h'; simp at h'
    · rw [ht] at h'
      simp only [Option.some.injEq,Prod.mk.injEq] at h'
      obtain ⟨rfl,rfl⟩ := h'
      have hs : IsSlot (port s) (slotDir s) := (isSlot_port s _).2 rfl
      refine ⟨?_,?_⟩
      · rw [occ,ite_eq_left hs,slotOf_port,← I.tail_term _ _ ht]
        rfl
      · rcases port_cases s with ⟨h1,h2⟩|⟨h1,h2⟩
        · have hd : slotDir s = 2 := by simp [slotDir,h1]
          rw [hd]; simp [h2]
        · have hd : slotDir s = 0 := by simp [slotDir]; omega
          rw [hd]; simp [h2]

theorem occ_injective {p q : Coord} {i j : Fin 4} (hi : pres p i = true) (hj : pres q j = true)
    (h : occ I p i = occ I q j) : p = q ∧ i = j := by
  have h1 := pos_occ I hi
  rw [h,pos_occ I hj] at h1
  simp only [Option.some.injEq,Prod.mk.injEq] at h1
  exact ⟨h1.1.symm,h1.2.symm⟩

/-! ## The rotation permutation -/

def unextFun (d : UDart m) : UDart m :=
  match pos I d with
  | some pj => occ I pj.1 (nextDir (pres pj.1) pj.2)
  | none => match d with
    | (.inr (.inr e),b) => innerDart (I.inext (e,b))
    | d => d

def uprevFun (d : UDart m) : UDart m :=
  match pos I d with
  | some pj => occ I pj.1 (prevDir (pres pj.1) pj.2)
  | none => match d with
    | (.inr (.inr e),b) => innerDart (I.iprev (e,b))
    | d => d

theorem unextFun_pos {d : UDart m} {p : Coord} {j : Fin 4} (h : pos I d = some (p,j)) :
    unextFun I d = occ I p (nextDir (pres p) j) := by
  unfold unextFun; rw [h]

theorem uprevFun_pos {d : UDart m} {p : Coord} {j : Fin 4} (h : pos I d = some (p,j)) :
    uprevFun I d = occ I p (prevDir (pres p) j) := by
  unfold uprevFun; rw [h]

theorem unextFun_inner {c : IDart m} {v : Fin k} (h : I.itail c = .inl v) :
    unextFun I (innerDart c) = innerDart (I.inext c) := by
  unfold unextFun; rw [pos_inner_nonterm I h]; rfl

theorem uprevFun_inner {c : IDart m} {v : Fin k} (h : I.itail c = .inl v) :
    uprevFun I (innerDart c) = innerDart (I.iprev c) := by
  unfold uprevFun; rw [pos_inner_nonterm I h]; rfl

theorem unextFun_occ {p : Coord} {j : Fin 4} (h : pres p j = true) :
    unextFun I (occ I p j) = occ I p (nextDir (pres p) j) :=
  unextFun_pos I (pos_occ I h)

theorem uprev_unext (d : UDart m) : uprevFun I (unextFun I d) = d := by
  rcases hp : pos I d with _|⟨p,j⟩
  · obtain ⟨c,v,rfl,hc⟩ := pos_none I hp
    rw [unextFun_inner I hc,uprevFun_inner I (I.next_tail c v hc),I.prev_next c v hc]
  · obtain ⟨hd,hj⟩ := occ_pos I hp
    rw [unextFun_pos I hp,uprevFun_pos I (pos_occ I (nextDir_pres _ _ hj)),
      prevDir_nextDir _ _ hj,hd]

theorem unext_uprev (d : UDart m) : unextFun I (uprevFun I d) = d := by
  rcases hp : pos I d with _|⟨p,j⟩
  · obtain ⟨c,v,rfl,hc⟩ := pos_none I hp
    rw [uprevFun_inner I hc,unextFun_inner I (I.prev_tail c v hc),I.next_prev c v hc]
  · obtain ⟨hd,hj⟩ := occ_pos I hp
    rw [uprevFun_pos I hp,unextFun_pos I (pos_occ I (prevDir_pres _ _ hj)),
      nextDir_prevDir _ _ hj,hd]

/-- The rotation of the glued graph. -/
def unext : Perm (UDart m) := ⟨unextFun I,uprevFun I,uprev_unext I,unext_uprev I⟩

/-- Reversal of darts. -/
def urev : Perm (UDart m) :=
  ⟨fun d => (d.1,!d.2),fun d => (d.1,!d.2),fun d => by simp,fun d => by simp⟩

@[simp] theorem unext_apply (d : UDart m) : unext I d = unextFun I d := rfl
@[simp] theorem urev_apply (d : UDart m) : urev (m:=m) d = (d.1,!d.2) := rfl

theorem uvertex_next (d : UDart m) : uvertex I (unext I d) = uvertex I d := by
  rw [unext_apply]
  rcases hp : pos I d with _|⟨p,j⟩
  · obtain ⟨c,v,rfl,hc⟩ := pos_none I hp
    rw [unextFun_inner I hc,uvertex_inner,uvertex_inner,hc,I.next_tail c v hc]
  · obtain ⟨_,hj⟩ := occ_pos I hp
    rw [unextFun_pos I hp,uvertex_of_pos I (pos_occ I (nextDir_pres _ _ hj)),
      uvertex_of_pos I hp]

theorem port_injective' : Function.Injective port := port_injective

theorem uvertex_rev_ne (d : UDart m) : uvertex I (urev d) ≠ uvertex I d := by
  rcases d with ⟨(e|e|e),b⟩
  · obtain ⟨⟨x,y⟩,he⟩ := e
    cases b <;> simp [uvertex,low,high,Fin.ext_iff]
  · obtain ⟨x,y⟩ := e
    cases b <;> simp [uvertex,low,high,Fin.ext_iff]
  · rw [urev_apply]
    change uvertex I (innerDart (e,!b)) ≠ uvertex I (innerDart (e,b))
    rw [uvertex_inner,uvertex_inner]
    have hne := I.rev_tail (e,b)
    rcases h1 : I.itail (e,!b) with v|s <;> rcases h2 : I.itail (e,b) with w|t <;>
      rw [h1,h2] at hne <;> simp only [ne_eq,reduceCtorEq,not_false_eq_true,Sum.inr.injEq,
        Sum.inl.injEq] at hne ⊢
    · exact hne
    · intro h; exact hne (port_injective h)

/-! ## Vertex cycles -/

/-- A base direction present at every grid vertex. -/
def baseDir (p : Coord) : Fin 4 := if p.2.val<1000 then 1 else 3

theorem baseDir_pres (p : Coord) : pres p (baseDir p) = true := by
  unfold baseDir; split_ifs with h
  · simp [h]
  · simp; omega

/-- Every grid vertex has a present horizontal direction as well. -/
theorem horiz_pres (p : Coord) : ∃ j, pres p j = true ∧ j ≠ baseDir p := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  by_cases h : hPres x y
  · refine ⟨0,by simp [h],?_⟩
    unfold baseDir; split_ifs <;> decide
  · refine ⟨2,?_,?_⟩
    · change decide ((0<x ∧ hPres (x-1) y) ∨ leftPort (⟨x,hx⟩,⟨y,hy⟩)) = true
      simp only [decide_eq_true_eq]
      left
      unfold hPres rem at h ⊢
      omega
    · unfold baseDir; split_ifs <;> decide

theorem unext_iter_occ (p : Coord) (j : Fin 4) (hj : pres p j = true) (i : Nat) :
    (unext I)^[i] (occ I p j) = occ I p ((nextDir (pres p))^[i] j) ∧
      pres p ((nextDir (pres p))^[i] j) = true := by
  induction i with
  | zero => exact ⟨rfl,hj⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1,unext_apply,
      unextFun_occ I ih.2]
    exact ⟨rfl,nextDir_pres _ _ ih.2⟩

theorem unext_iter_inner (c : IDart m) (v : Fin k) (hc : I.itail c = .inl v) (i : Nat) :
    (unext I)^[i] (innerDart c) = innerDart (I.inext^[i] c) ∧ I.itail (I.inext^[i] c) = .inl v := by
  induction i with
  | zero => exact ⟨rfl,hc⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1,unext_apply,
      unextFun_inner I ih.2]
    exact ⟨rfl,I.next_tail _ _ ih.2⟩

theorem vertex_sameCycle_grid (p : Coord) (d : UDart m) (hd : uvertex I d = .inl p) :
    (unext I).SameCycle (occ I p (baseDir p)) d := by
  obtain ⟨j,hj⟩ := uvertex_inl I hd
  obtain ⟨hocc,hpj⟩ := occ_pos I hj
  obtain ⟨i,-,hi⟩ := nextDir_reach (pres p) (baseDir p) j (baseDir_pres p) hpj
  have h := (unext_iter_occ I p (baseDir p) (baseDir_pres p) i).1
  rw [hi,hocc] at h
  rw [← h]
  exact sameCycle_iterate _ _ _

/-- Explicit cyclic coordinates of every vertex rotation of the glued graph. -/
noncomputable def vertexCycle (x : UVertex k) : CycleCoordinates (unext I) (uvertex I) x := by
  classical
  match x with
  | .inl p =>
    refine cycleCoordinatesOfSameCycle (unext I) (uvertex I) (.inl p) (occ I p (baseDir p))
      (uvertex_of_pos I (pos_occ I (baseDir_pres p))) ?_ (uvertex_next I)
      (vertex_sameCycle_grid I p)
    rw [unext_apply,unextFun_occ I (baseDir_pres p)]
    intro h
    obtain ⟨j,hj,hne⟩ := horiz_pres p
    have := (occ_injective I (nextDir_pres _ _ (baseDir_pres p)) (baseDir_pres p) h).2
    exact nextDir_ne (pres p) (baseDir p) j (baseDir_pres p) hj hne.symm this
  | .inr v =>
    have hv := I.vertex_reach v
    let b := Classical.choose hv
    have hb := Classical.choose_spec hv
    refine cycleCoordinatesOfSameCycle (unext I) (uvertex I) (.inr v) (innerDart b)
      (by rw [uvertex_inner,hb.1]) ?_ (uvertex_next I) ?_
    · rw [unext_apply,unextFun_inner I hb.1]
      exact fun h => I.next_ne b v hb.1 (innerDart_injective h)
    · intro d hd
      obtain ⟨c,rfl,hc⟩ := uvertex_inr I hd
      obtain ⟨i,hi⟩ := hb.2 c hc
      have h := (unext_iter_inner I b v hb.1 i).1
      rw [hi] at h
      rw [← h]
      exact sameCycle_iterate _ _ _

end HananiTutteGenusThree.Upper
