import HananiTutteGenusThree.GridGraph

set_option linter.deprecated false

namespace HananiTutteGenusThree.Grid

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

abbrev NatCoord := Nat × Nat

def bend (s b j : Nat) : Nat := if s≤b+1 then 108-j else 102+j
def rise (s b j : Nat) : Nat := if s≤b+1 then b+1+j-(s+j) else s+j-(b+1+j)

def routeLength (s A b j : Nat) : Nat := (bend s b j-101)+rise s b j+(A-bend s b j)

/-- The explicit left-to-right route in lattice coordinates, at each integer step. -/
def routePoint (s _A b j k : Nat) : NatCoord :=
  let q := bend s b j
  let u := q-101
  let v := rise s b j
  if k≤u then (101+k,s+j)
  else if k≤u+v then
    (q,if s≤b+1 then s+j+(k-u) else s+j-(k-u))
  else (q+(k-u-v),b+1+j)

def InRoute (s A b j : Nat) (p : NatCoord) : Prop :=
  (101≤p.1 ∧ p.1≤bend s b j ∧ p.2=s+j) ∨
  (p.1=bend s b j ∧ min (s+j) (b+1+j)≤p.2 ∧ p.2≤max (s+j) (b+1+j)) ∨
  (bend s b j≤p.1 ∧ p.1≤A ∧ p.2=b+1+j)

def UnitStep (p q : NatCoord) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

theorem bend_bounds (s b j : Nat) (hj:j<7) : 102≤bend s b j ∧ bend s b j≤108 := by
  unfold bend
  split_ifs <;> omega

theorem route_start (s A b j : Nat) : routePoint s A b j 0=(101,s+j) := by
  simp [routePoint]

theorem route_end (s A b j : Nat) (hA:110≤A) (hj:j<7) :
    routePoint s A b j (routeLength s A b j)=(A,b+1+j) := by
  have hq := bend_bounds s b j hj
  unfold routePoint routeLength
  dsimp only
  rw [if_neg (by omega),if_neg (by omega)]
  exact Prod.ext (by omega) rfl

theorem routePoint_mem (s A b j k : Nat) (hA:110≤A) (hj:j<7)
    (hk:k≤routeLength s A b j) : InRoute s A b j (routePoint s A b j k) := by
  have hq := bend_bounds s b j hj
  unfold routeLength at hk
  unfold routePoint InRoute
  by_cases h:s≤b+1
  · simp only [bend,h,ite_true,rise] at *
    split_ifs <;> simp <;> omega
  · simp only [bend,h,ite_false,rise] at *
    split_ifs <;> simp <;> omega

theorem routePoint_injective (s A b j k l : Nat) (hA:110≤A) (hj:j<7)
    (hk:k≤routeLength s A b j) (hl:l≤routeLength s A b j)
    (h:routePoint s A b j k=routePoint s A b j l) : k=l := by
  have hq := bend_bounds s b j hj
  unfold routeLength at hk hl
  unfold routePoint at h
  by_cases hshift:s≤b+1
  · simp only [bend,rise,hshift,ite_true] at *
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · simp only [bend,rise,hshift,ite_false] at *
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem routePoint_step (s A b j k : Nat) (hA:110≤A) (hj:j<7)
    (hk:k<routeLength s A b j) :
    UnitStep (routePoint s A b j k) (routePoint s A b j (k+1)) := by
  have hq := bend_bounds s b j hj
  unfold routeLength at hk
  unfold routePoint UnitStep
  by_cases hshift:s≤b+1
  · simp only [bend,rise,hshift,ite_true] at hq hk ⊢
    split_ifs <;> simp <;> omega
  · simp only [bend,rise,hshift,ite_false] at hq hk ⊢
    split_ifs <;> simp <;> omega

/-- The seven route supports are pairwise disjoint, including both endpoints. -/
theorem routes_disjoint (s A b j k : Nat) (hj:j<7) (hk:k<7) (hne:j≠k)
    (p : NatCoord) (h : InRoute s A b j p) (h' : InRoute s A b k p) : False := by
  unfold InRoute at h h'
  by_cases hshift:s≤b+1
  · simp only [bend,hshift,ite_true] at h h'
    rcases h with h|h|h <;> rcases h' with h'|h'|h' <;> omega
  · simp only [bend,hshift,ite_false] at h h'
    rcases h with h|h|h <;> rcases h' with h'|h'|h' <;> omega

theorem route_bounds (s A b j : Nat) (hA:110≤A) (hj:j<7)
    (p : NatCoord) (h:InRoute s A b j p) :
    101≤p.1 ∧ p.1≤A ∧ min (s+j) (b+1+j)≤p.2 ∧ p.2≤max (s+j) (b+1+j) := by
  have hq := bend_bounds s b j hj
  rcases h with h|h|h <;> omega

theorem route_start_column (s A b j : Nat) (hj:j<7)
    (p : NatCoord) (h:InRoute s A b j p) (hx:p.1=101) : p.2=s+j := by
  have hq := bend_bounds s b j hj
  rcases h with h|h|h <;> omega

theorem route_end_column (s A b j : Nat) (hA:110≤A) (hj:j<7)
    (p : NatCoord) (h:InRoute s A b j p) (hx:p.1=A) : p.2=b+1+j := by
  have hq := bend_bounds s b j hj
  rcases h with h|h|h <;> omega

def reflect (p : NatCoord) : NatCoord := (1000-p.1,p.2)
def LeftRoute (a b j : Nat) (p : NatCoord) : Prop := InRoute 480 a b j p
def RightRoute (a b j : Nat) (p : NatCoord) : Prop := InRoute 481 (1000-(a+9)) b j (reflect p)

/-- All portions of the new auxiliary connector (the top traverse is y=950). -/
def Aux (p : NatCoord) : Prop :=
  (p.1=101 ∧ 470≤p.2 ∧ p.2≤480) ∨
  (p.2=470 ∧ 50≤p.1 ∧ p.1≤101) ∨
  (p.1=50 ∧ 470≤p.2 ∧ p.2≤950) ∨
  (p.2=950 ∧ 50≤p.1 ∧ p.1≤950) ∨
  (p.1=950 ∧ 495≤p.2 ∧ p.2≤950) ∨
  (p.2=495 ∧ 899≤p.1 ∧ p.1≤950) ∨
  (p.1=899 ∧ 487≤p.2 ∧ p.2≤495)

theorem left_right_disjoint (a b j k : Nat) (ha:110≤a) (ha':a+9≤890)
    (hj:j<7) (hk:k<7) (p : NatCoord) (h:LeftRoute a b j p) (h':RightRoute a b k p) : False := by
  have hb1 := route_bounds 480 a b j ha hj p h
  have hb2 := route_bounds 481 (1000-(a+9)) b k (by omega) hk (reflect p) h'
  simp [reflect] at hb2
  omega

theorem left_meets_block_only_target (a b j : Nat) (ha:110≤a) (hj:j<7)
    (p : NatCoord) (h:LeftRoute a b j p) (hx:a≤p.1) :
    p=(a,b+1+j) := by
  have hb := route_bounds 480 a b j ha hj p h
  have he : p.1=a := by omega
  exact Prod.ext he (route_end_column 480 a b j ha hj p h he)

theorem right_meets_block_only_target (a b j : Nat) (ha':a+9≤890) (hj:j<7)
    (p : NatCoord) (h:RightRoute a b j p) (hx:p.1≤a+9) :
    p=(a+9,b+1+j) := by
  have hb := route_bounds 481 (1000-(a+9)) b j (by omega) hj (reflect p) h
  have he : (reflect p).1=1000-(a+9) := by simp [reflect] at hb ⊢; omega
  have hy := route_end_column 481 (1000-(a+9)) b j (by omega) hj (reflect p) h he
  simp [reflect] at he hy
  exact Prod.ext (by omega) hy

theorem aux_left_intersection (a b j : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) (p : NatCoord)
    (h:LeftRoute a b j p) (haux:Aux p) : p=(101,480) ∧ j=0 := by
  have hbounds := route_bounds 480 a b j ha hj p h
  have hstart : p.1=101 → p.2=480+j := route_start_column 480 a b j hj p h
  unfold Aux at haux
  rcases haux with haux|haux|haux|haux|haux|haux|haux <;>
    first
    | omega
    | have hh : p.1=101 := by omega
      have hy := hstart hh
      exact ⟨Prod.ext (by omega) (by omega),by omega⟩

theorem aux_right_intersection (a b j : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) (p : NatCoord)
    (h:RightRoute a b j p) (haux:Aux p) : p=(899,487) ∧ j=6 := by
  have hbounds := route_bounds 481 (1000-(a+9)) b j (by omega) hj (reflect p) h
  have hstart : (reflect p).1=101 → (reflect p).2=481+j :=
    route_start_column 481 (1000-(a+9)) b j hj (reflect p) h
  simp only [reflect] at hbounds hstart
  unfold Aux at haux
  rcases haux with haux|haux|haux|haux|haux|haux|haux <;>
    first
    | omega
    | have hh : 1000-p.1=101 := by omega
      have hy := hstart hh
      exact ⟨Prod.ext (by omega) (by omega),by omega⟩

/-- The connector avoids the entire candidate block. -/
theorem aux_avoids_block (a b : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (p : NatCoord)
    (haux:Aux p) : ¬(a≤p.1 ∧ p.1≤a+9 ∧ b≤p.2 ∧ p.2≤b+9) := by
  unfold Aux at haux
  rcases haux with haux|haux|haux|haux|haux|haux|haux <;> omega

def auxPoint (k : Nat) : NatCoord :=
  if k≤10 then (101,480-k)
  else if k≤61 then (101-(k-10),470)
  else if k≤541 then (50,470+(k-61))
  else if k≤1441 then (50+(k-541),950)
  else if k≤1896 then (950,950-(k-1441))
  else if k≤1947 then (950-(k-1896),495)
  else (899,495-(k-1947))

theorem auxPoint_mem (k : Nat) (hk:k≤1955) : Aux (auxPoint k) := by
  unfold auxPoint Aux
  split_ifs <;> simp <;> omega

theorem auxPoint_step (k : Nat) (hk:k<1955) : UnitStep (auxPoint k) (auxPoint (k+1)) := by
  unfold auxPoint UnitStep
  split_ifs <;> simp <;> omega

theorem auxPoint_injective (k l : Nat) (hk:k≤1955) (hl:l≤1955)
    (h:auxPoint k=auxPoint l) : k=l := by
  unfold auxPoint at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem aux_exact_endpoints :
    auxPoint 0=(101,480) ∧ auxPoint 1955=(899,487) ∧ auxPoint 991=(500,950) := by decide

#print axioms routePoint_step
#print axioms routePoint_injective
#print axioms routes_disjoint
#print axioms aux_left_intersection
#print axioms aux_right_intersection
#print axioms auxPoint_step
#print axioms auxPoint_injective

end HananiTutteGenusThree.Grid
