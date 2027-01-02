import HananiTutteGenusThree.GridRouteAdj

namespace HananiTutteGenusThree.Grid
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- A genuine simple path in the explicit graph K. -/
structure KPath (v w : KVertex) where
  length : Nat
  point : Fin (length+1) → KVertex
  inj : Function.Injective point
  start : point 0=v
  finish : point ⟨length,by omega⟩=w
  step : ∀ i : Fin length, Adj (point ⟨i.val,by omega⟩) (point ⟨i.val+1,by omega⟩)

theorem toGrid_inj_of_bounds {p q : NatCoord} (hp:p.1≤1000 ∧ p.2≤1000)
    (hq:q.1≤1000 ∧ q.2≤1000) (h:toGrid p=toGrid q) : p=q := by
  have hp' := toGrid_exact p hp.1 hp.2
  have hq' := toGrid_exact q hq.1 hq.2
  exact Prod.ext (hp'.1.symm.trans ((congrArg (fun z : Coord=>z.1.val) h).trans hq'.1))
    (hp'.2.symm.trans ((congrArg (fun z : Coord=>z.2.val) h).trans hq'.2))

def liftPath (n : Nat) (p : Nat→NatCoord)
    (hb:∀ k≤n,(p k).1≤1000 ∧ (p k).2≤1000)
    (hi:∀ k l,k≤n → l≤n → p k=p l → k=l)
    (hs:∀ k<n,Adj (.inl (toGrid (p k))) (.inl (toGrid (p (k+1)))) ) :
    KPath (.inl (toGrid (p 0))) (.inl (toGrid (p n))) where
  length:=n
  point:=fun k => .inl (toGrid (p k.val))
  inj:=by
    intro i j h
    apply Fin.ext
    exact hi _ _ (by omega) (by omega) (toGrid_inj_of_bounds (hb _ (by omega)) (hb _ (by omega)) (Sum.inl.inj h))
  start:=rfl
  finish:=rfl
  step:=fun i=>hs _ i.isLt

theorem left_route_bounds (a b j k : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) (hk:k≤routeLength 480 a b j) :
    (routePoint 480 a b j k).1≤1000 ∧ (routePoint 480 a b j k).2≤1000 := by
  have h := route_bounds 480 a b j ha hj _ (routePoint_mem _ _ _ _ _ ha hj hk)
  omega

def leftPath (a b j : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) :
    KPath (.inl (toGrid (101,480+j))) (.inl (toGrid (a,b+1+j))) := by
  let n := routeLength 480 a b j
  let p := routePoint 480 a b j
  have H := liftPath n p (fun k hk=>left_route_bounds a b j k ha ha' hb hb' hj hk)
    (fun k l hk hl h=>routePoint_injective 480 a b j k l ha hj hk hl h)
    (fun k hk=>left_route_adj a b j k ha ha' hb hb' hj hk)
  have hs : p 0=(101,480+j) := route_start _ _ _ _
  have hf : p n=(a,b+1+j) := route_end _ _ _ _ ha hj
  rw [hs,hf] at H
  exact H

def rightPoint (a b j k : Nat) : NatCoord :=
  reflect (routePoint 481 (1000-(a+9)) b j k)

theorem right_route_point_mem (a b j k : Nat) (ha':a+9≤890)
    (hj:j<7) (hk:k≤routeLength 481 (1000-(a+9)) b j) :
    RightRoute a b j (rightPoint a b j k) := by
  let p := routePoint 481 (1000-(a+9)) b j k
  have hm := routePoint_mem 481 (1000-(a+9)) b j k (by omega) hj hk
  have hbound := route_bounds 481 (1000-(a+9)) b j (by omega) hj p hm
  have he : reflect (reflect p)=p := Prod.ext (by simp [reflect]; omega) rfl
  change InRoute 481 (1000-(a+9)) b j (reflect (reflect p))
  rw [he]
  exact hm

theorem right_route_bounds (a b j k : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) (hk:k≤routeLength 481 (1000-(a+9)) b j) :
    (rightPoint a b j k).1≤1000 ∧ (rightPoint a b j k).2≤1000 := by
  let p := routePoint 481 (1000-(a+9)) b j k
  have hm := routePoint_mem 481 (1000-(a+9)) b j k (by omega) hj hk
  have hbound := route_bounds 481 (1000-(a+9)) b j (by omega) hj p hm
  change (reflect p).1≤1000 ∧ (reflect p).2≤1000
  simp [reflect]
  omega

theorem right_route_step (a b j k : Nat) (ha':a+9≤890) (hj:j<7)
    (hk:k<routeLength 481 (1000-(a+9)) b j) :
    UnitStep (rightPoint a b j k) (rightPoint a b j (k+1)) := by
  let p := routePoint 481 (1000-(a+9)) b j
  have h := routePoint_step 481 (1000-(a+9)) b j k (by omega) hj hk
  have hb1 := route_bounds 481 (1000-(a+9)) b j (by omega) hj (p k)
    (routePoint_mem _ _ _ _ _ (by omega) hj (by omega))
  have hb2 := route_bounds 481 (1000-(a+9)) b j (by omega) hj (p (k+1))
    (routePoint_mem _ _ _ _ _ (by omega) hj (by omega))
  change UnitStep (p k) (p (k+1)) at h
  change UnitStep (reflect (p k)) (reflect (p (k+1)))
  simp [UnitStep,reflect] at h ⊢
  omega

theorem right_route_inj (a b j k l : Nat) (ha':a+9≤890) (hj:j<7)
    (hk:k≤routeLength 481 (1000-(a+9)) b j)
    (hl:l≤routeLength 481 (1000-(a+9)) b j)
    (he:rightPoint a b j k=rightPoint a b j l) : k=l := by
  let p := routePoint 481 (1000-(a+9)) b j
  have h1 := route_bounds 481 (1000-(a+9)) b j (by omega) hj (p k)
    (routePoint_mem _ _ _ _ _ (by omega) hj hk)
  have h2 := route_bounds 481 (1000-(a+9)) b j (by omega) hj (p l)
    (routePoint_mem _ _ _ _ _ (by omega) hj hl)
  have h := congrArg Prod.fst he
  have h' := congrArg Prod.snd he
  change (reflect (p k)).1=(reflect (p l)).1 at h
  change (reflect (p k)).2=(reflect (p l)).2 at h'
  simp only [reflect] at h h'
  change 101≤(p k).1 ∧ (p k).1≤1000-(a+9) ∧ _ at h1
  change 101≤(p l).1 ∧ (p l).1≤1000-(a+9) ∧ _ at h2
  have he' : p k=p l := Prod.ext (by omega) h'
  exact routePoint_injective _ _ _ _ _ _ (by omega) hj hk hl he'

def rightPath (a b j : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) :
    KPath (.inl (toGrid (899,481+j))) (.inl (toGrid (a+9,b+1+j))) := by
  let n := routeLength 481 (1000-(a+9)) b j
  let p := rightPoint a b j
  have H := liftPath n p (fun k hk=>right_route_bounds a b j k ha ha' hb hb' hj hk)
    (fun k l hk hl h=>right_route_inj a b j k l ha' hj hk hl h)
    (fun k hk=>right_unit_adj a b j ha ha' hb hb' hj
      (right_route_point_mem a b j k ha' hj (by omega))
      (right_route_point_mem a b j (k+1) ha' hj (by omega))
      (right_route_step a b j k ha' hj hk))
  have hs : p 0=(899,481+j) := by
    change reflect (routePoint 481 (1000-(a+9)) b j 0)=_
    rw [route_start]
    rfl
  have hf : p n=(a+9,b+1+j) := by
    change reflect (routePoint 481 (1000-(a+9)) b j n)=_
    rw [show n=routeLength 481 (1000-(a+9)) b j from rfl,route_end _ _ _ _ (by omega) hj]
    simp [reflect]; omega
  rw [hs,hf] at H
  exact H

def auxPath : KPath (.inl (toGrid (101,480))) (.inl (toGrid (899,487))) := by
  have H := liftPath 1955 auxPoint (fun k hk => by
    have hm := auxPoint_mem k hk
    rcases hm with h|h|h|h|h|h|h <;> omega)
    (fun k l hk hl h=>auxPoint_injective k l hk hl h) (fun k hk=>aux_route_adj k hk)
  exact H

theorem star_edge (s : Fin 12) : Adj (.inr (centerOf s)) (.inl (port s)) :=
  ⟨(.inr (.inr s),false),rfl,rfl⟩

#print axioms leftPath
#print axioms rightPath
#print axioms auxPath
#print axioms star_edge
end HananiTutteGenusThree.Grid
