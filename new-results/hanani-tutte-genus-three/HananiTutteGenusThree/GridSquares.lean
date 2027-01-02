import HananiTutteGenusThree.GridGraph

set_option linter.deprecated false

namespace HananiTutteGenusThree.Grid

set_option maxHeartbeats 500000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def unitSquare (c : Cell) : Finset Coord :=
  {(low c.1,low c.2),(high c.1,low c.2),(high c.1,high c.2),(low c.1,high c.2)}

def offset : Fin 4 → Int × Int := ![(1,0),(-1,0),(0,1),(0,-1)]

/-- Only the 256 local direction combinations are checked, never the million-vertex grid. -/
theorem four_offsets :
    ∀ a b c d : Fin 4,
      offset a+offset b+offset c+offset d=0 →
      offset a+offset b≠0 → offset b+offset c≠0 →
      offset c= -offset a ∧ offset d= -offset b ∧
        ((offset a).1=0 ↔ (offset b).1≠0) := by decide

theorem step_offset {p q : Coord} (h : GridStep p q) :
    ∃ a : Fin 4, (q.1.val:Int)-(p.1.val:Int)=(offset a).1 ∧
      (q.2.val:Int)-(p.2.val:Int)=(offset a).2 := by
  rcases h with ⟨h1,h2|h2⟩|⟨h1,h2|h2⟩
  · refine ⟨0,?_,?_⟩ <;> simp [offset]
    · omega
    · simp [h1]
  · refine ⟨1,?_,?_⟩ <;> simp [offset]
    · omega
    · simp [h1]
  · refine ⟨2,?_,?_⟩ <;> simp [offset]
    · simp [h1]
    · omega
  · refine ⟨3,?_,?_⟩ <;> simp [offset]
    · simp [h1]
    · omega

theorem grid_four_cycle_square (p q r s : Coord) (hpr:p≠r) (hqs:q≠s)
    (hpq:GridStep p q) (hqr:GridStep q r) (hrs:GridStep r s) (hsp:GridStep s p) :
    ∃ c : Cell, ({p,q,r,s} : Finset Coord)=unitSquare c := by
  obtain ⟨a,hax,hay⟩ := step_offset hpq
  obtain ⟨b,hbx,hby⟩ := step_offset hqr
  obtain ⟨c,hcx,hcy⟩ := step_offset hrs
  obtain ⟨d,hdx,hdy⟩ := step_offset hsp
  have hz : offset a+offset b+offset c+offset d=0 := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> omega
  have hab : offset a+offset b≠0 := by
    intro he
    apply hpr
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hbc : offset b+offset c≠0 := by
    intro he
    apply hqs
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨hc,hd,hperp⟩ := four_offsets a b c d hz hab hbc
  rw [hc] at hcx hcy
  simp only [Prod.fst_neg,Prod.snd_neg] at hcx hcy
  clear hz hab hbc hc hd hdx hdy hpq hqr hrs hsp hpr hqs
  rcases p with ⟨px,py⟩
  rcases q with ⟨qx,qy⟩
  rcases r with ⟨rx,ry⟩
  rcases s with ⟨sx,sy⟩
  fin_cases a <;> fin_cases b <;> simp [offset] at hax hay hbx hby hcx hcy hperp
  all_goals
    have hx : min px.val rx.val<1000 := by omega
    have hy : min py.val ry.val<1000 := by omega
    let x : Fin 1000 := ⟨min px.val rx.val,hx⟩
    let y : Fin 1000 := ⟨min py.val ry.val,hy⟩
    refine ⟨(x,y),?_⟩
    ext z
    rcases z with ⟨zx,zy⟩
    simp only [unitSquare,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Fin.ext_iff,low,high]
    dsimp [x,y]
    omega

/-- A corner of each unit square with an interior vertical coordinate. -/
def anchorCorner (c : Cell) : Coord :=
  (low c.1, if c.2.val=0 then high c.2 else low c.2)
def anchorH (c : Cell) : Coord := (high c.1,(anchorCorner c).2)
def anchorV (c : Cell) : Coord :=
  (low c.1, if c.2.val=0 then low c.2 else high c.2)

theorem anchor_mem (c : Cell) : anchorCorner c∈unitSquare c := by
  by_cases h:c.2.val=0 <;> simp [anchorCorner,unitSquare,h]

theorem anchorH_mem (c : Cell) : anchorH c∈unitSquare c := by
  by_cases h:c.2.val=0 <;> simp [anchorH,anchorCorner,unitSquare,h]

theorem anchorV_mem (c : Cell) : anchorV c∈unitSquare c := by
  by_cases h:c.2.val=0 <;> simp [anchorV,unitSquare,h]

theorem anchor_neighbors (c : Cell) {q : Coord} (hq:q∈unitSquare c) (h:GridStep (anchorCorner c) q) :
    q=anchorH c ∨ q=anchorV c := by
  rcases q with ⟨qx,qy⟩
  simp only [unitSquare,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Fin.ext_iff,low,high] at hq
  by_cases hc:c.2.val=0 <;>
    simp only [GridStep,anchorCorner,anchorH,anchorV,low,high,hc,if_true,if_false,Prod.mk.injEq,Fin.ext_iff] at h ⊢ <;> omega

theorem anchor_y_interior (c : Cell) :
    0<(anchorCorner c).2.val ∧ (anchorCorner c).2.val<1000 := by
  unfold anchorCorner
  split_ifs <;> simp [low,high] <;> omega

def upDart (p : Coord) (h:p.2.val<1000) : Dart :=
  (.inr (.inl (p.1,⟨p.2.val,h⟩)),false)

def downDart (p : Coord) (h:0<p.2.val) : Dart :=
  (.inr (.inl (p.1,⟨p.2.val-1,by omega⟩)),true)

theorem up_tail (p : Coord) (h:p.2.val<1000) : tail (upDart p h)=.inl p := by
  rcases p with ⟨x,y⟩
  simp [upDart,tail,ends,low,Fin.ext_iff]

theorem down_tail (p : Coord) (h:0<p.2.val) : tail (downDart p h)=.inl p := by
  rcases p with ⟨x,y⟩
  change 0<y.val at h
  simp [downDart,tail,ends,high,Fin.ext_iff]
  omega

theorem anchor_three_darts (c : Cell) (d : Dart)
    (ht:tail d=.inl (anchorCorner c)) (hh:head d=.inl (anchorH c)) :
    ∃ e f : Dart, tail e=tail d ∧ tail f=tail d ∧ d≠e ∧ d≠f ∧ e≠f := by
  obtain ⟨hy,hy'⟩ := anchor_y_interior c
  let e := upDart (anchorCorner c) hy'
  let f := downDart (anchorCorner c) hy
  refine ⟨e,f,by rw [up_tail,ht],by rw [down_tail,ht],?_,?_,?_⟩
  · intro he
    rw [he] at hh
    have hx := congrArg (fun z : KVertex => match z with | .inl p => p.1.val | .inr _ => 0) hh
    change c.1.val=c.1.val+1 at hx
    omega
  · intro he
    rw [he] at hh
    have hx := congrArg (fun z : KVertex => match z with | .inl p => p.1.val | .inr _ => 0) hh
    change c.1.val=c.1.val+1 at hx
    omega
  · intro he
    have h := congrArg Prod.snd he
    simp [e,f,upDart,downDart] at h



#print axioms grid_four_cycle_square
#print axioms anchor_three_darts
end HananiTutteGenusThree.Grid
