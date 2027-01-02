import HananiTutteGenusThree.GridRouting

namespace HananiTutteGenusThree.Grid

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def toGrid (p : NatCoord) : Coord :=
  (⟨p.1%1001,Nat.mod_lt _ (by decide)⟩,⟨p.2%1001,Nat.mod_lt _ (by decide)⟩)

theorem toGrid_exact (p : NatCoord) (hx:p.1≤1000) (hy:p.2≤1000) :
    (toGrid p).1.val=p.1 ∧ (toGrid p).2.val=p.2 := by
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem horizontalAdj (p q : NatCoord) (hp:p.1≤1000 ∧ p.2≤1000)
    (hq:q.1≤1000 ∧ q.2≤1000) (hx:p.1+1=q.1) (hy:p.2=q.2)
    (hn:¬((p.1=100 ∨ p.1=899) ∧ 480≤p.2 ∧ p.2≤487)) :
    Adj (.inl (toGrid p)) (.inl (toGrid q)) := by
  let e : HAll := (⟨p.1,by omega⟩,⟨p.2,by omega⟩)
  have hn' : ¬Removed e := hn
  let d : Dart := (.inl ⟨e,hn'⟩,false)
  have hp' := toGrid_exact p hp.1 hp.2
  have hq' := toGrid_exact q hq.1 hq.2
  refine ⟨d,?_,?_⟩
  · change Sum.inl (low e.1,e.2)=Sum.inl (toGrid p)
    congr 1
    exact Prod.ext (Fin.ext hp'.1.symm) (Fin.ext hp'.2.symm)
  · change Sum.inl (high e.1,e.2)=Sum.inl (toGrid q)
    congr 1
    exact Prod.ext (Fin.ext (hx.trans hq'.1.symm)) (Fin.ext (hy.trans hq'.2.symm))

theorem verticalAdj (p q : NatCoord) (hp:p.1≤1000 ∧ p.2≤1000)
    (hq:q.1≤1000 ∧ q.2≤1000) (hx:p.1=q.1) (hy:p.2+1=q.2) :
    Adj (.inl (toGrid p)) (.inl (toGrid q)) := by
  let e : VEdge := (⟨p.1,by omega⟩,⟨p.2,by omega⟩)
  let d : Dart := (.inr (.inl e),false)
  have hp' := toGrid_exact p hp.1 hp.2
  have hq' := toGrid_exact q hq.1 hq.2
  refine ⟨d,?_,?_⟩
  · change Sum.inl (e.1,low e.2)=Sum.inl (toGrid p)
    congr 1
    exact Prod.ext (Fin.ext hp'.1.symm) (Fin.ext hp'.2.symm)
  · change Sum.inl (e.1,high e.2)=Sum.inl (toGrid q)
    congr 1
    exact Prod.ext (Fin.ext (hx.trans hq'.1.symm)) (Fin.ext (hy.trans hq'.2.symm))

theorem unitStep_adj (p q : NatCoord) (hp:p.1≤1000 ∧ p.2≤1000)
    (hq:q.1≤1000 ∧ q.2≤1000) (hs:UnitStep p q)
    (hnp:p.2=q.2 → p.1+1=q.1 → ¬((p.1=100 ∨ p.1=899) ∧ 480≤p.2 ∧ p.2≤487))
    (hnq:p.2=q.2 → q.1+1=p.1 → ¬((q.1=100 ∨ q.1=899) ∧ 480≤q.2 ∧ q.2≤487)) :
    Adj (.inl (toGrid p)) (.inl (toGrid q)) := by
  rcases hs with ⟨hy,hx|hx⟩|⟨hx,hy|hy⟩
  · exact horizontalAdj p q hp hq hx hy (hnp hy hx)
  · exact adj_symm (horizontalAdj q p hq hp hx hy.symm (hnq hy hx))
  · exact verticalAdj p q hp hq hx hy
  · exact adj_symm (verticalAdj q p hq hp hx.symm hy)

theorem left_unit_adj (a b j : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) {p q : NatCoord}
    (hp:LeftRoute a b j p) (hq:LeftRoute a b j q) (hs:UnitStep p q) :
    Adj (.inl (toGrid p)) (.inl (toGrid q)) := by
  have hp' := route_bounds 480 a b j ha hj p hp
  have hq' := route_bounds 480 a b j ha hj q hq
  apply unitStep_adj p q (by omega) (by omega) hs <;> omega

theorem right_unit_adj (a b j : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) {p q : NatCoord}
    (hp:RightRoute a b j p) (hq:RightRoute a b j q) (hs:UnitStep p q) :
    Adj (.inl (toGrid p)) (.inl (toGrid q)) := by
  have hp' := route_bounds 481 (1000-(a+9)) b j (by omega) hj (reflect p) hp
  have hq' := route_bounds 481 (1000-(a+9)) b j (by omega) hj (reflect q) hq
  simp [reflect] at hp' hq'
  apply unitStep_adj p q (by omega) (by omega) hs <;> omega

theorem aux_unit_adj {p q : NatCoord} (hp:Aux p) (hq:Aux q) (hs:UnitStep p q) :
    Adj (.inl (toGrid p)) (.inl (toGrid q)) := by
  have hbound (r : NatCoord) (hr:Aux r) : r.1≤1000 ∧ r.2≤1000 := by
    rcases hr with h|h|h|h|h|h|h <;> omega
  apply unitStep_adj p q (hbound p hp) (hbound q hq) hs
  · intro hy hx hbad
    rcases hp with h|h|h|h|h|h|h <;>
    rcases hq with h'|h'|h'|h'|h'|h'|h' <;> omega
  · intro hy hx hbad
    rcases hp with h|h|h|h|h|h|h <;>
    rcases hq with h'|h'|h'|h'|h'|h'|h' <;> omega

theorem left_route_adj (a b j k : Nat) (ha:110≤a) (ha':a+9≤890)
    (hb:110≤b) (hb':b+9≤890) (hj:j<7) (hk:k<routeLength 480 a b j) :
    Adj (.inl (toGrid (routePoint 480 a b j k)))
        (.inl (toGrid (routePoint 480 a b j (k+1)))) := by
  apply left_unit_adj a b j ha ha' hb hb' hj
  · exact routePoint_mem _ _ _ _ _ ha hj (by omega)
  · exact routePoint_mem _ _ _ _ _ ha hj (by omega)
  · exact routePoint_step _ _ _ _ _ ha hj hk

theorem aux_route_adj (k : Nat) (hk:k<1955) :
    Adj (.inl (toGrid (auxPoint k))) (.inl (toGrid (auxPoint (k+1)))) :=
  aux_unit_adj (auxPoint_mem _ (by omega)) (auxPoint_mem _ (by omega)) (auxPoint_step _ hk)

#print axioms left_route_adj
#print axioms right_unit_adj
#print axioms aux_route_adj

end HananiTutteGenusThree.Grid
