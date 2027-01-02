import HananiTutteGenusThree.AuxPaths

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

set_option linter.unusedTactic false

set_option linter.deprecated false

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false
def leftAuxToSpine (b : Block) :
    KPath (.inl (toGrid (500,950))) (.inl (toGrid (westSpine b 0))) := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  let a:=blockX b
  let y:=blockY b
  let m:=991
  let n:=routeLength 480 a y 0
  let p:=fun k=>auxPoint (991-k)
  let q:=routePoint 480 a y 0
  have hpend : p m=q 0 := by simp [p,m,q,aux_exact_endpoints,route_start]
  have hp (k : Nat) (hk:k≤m) : (p k).1≤1000 ∧ (p k).2≤1000 := aux_bounds _ (by omega)
  have hq (k : Nat) (hk:k≤n) : (q k).1≤1000 ∧ (q k).2≤1000 :=
    left_route_bounds a y 0 k ha ha' hb hb' (by decide) hk
  have hpi (k l : Nat) (hk:k≤m) (hl:l≤m) (he:p k=p l) : k=l := by
    have he' := auxPoint_injective (991-k) (991-l) (by omega) (by omega) he
    dsimp [m] at hk hl
    omega
  have hqi (k l : Nat) (hk:k≤n) (hl:l≤n) (he:q k=q l) : k=l :=
    routePoint_injective 480 a y 0 k l ha (by decide) hk hl he
  have hcross (k l : Nat) (hk:k≤m) (hl:l≤n) (he:p k=q l) : k=m ∧ l=0 := by
    have hm : Aux (p k) := auxPoint_mem _ (by omega)
    have hr : LeftRoute a y 0 (q l) := routePoint_mem _ _ _ _ _ ha (by decide) hl
    obtain ⟨he',_⟩ := aux_left_intersection a y 0 ha ha' hb hb' (by decide) (q l) hr (he ▸ hm)
    have hq0 : q 0=(101,480) := route_start _ _ _ _
    have hpm : p m=(101,480) := hpend.trans hq0
    exact ⟨hpi k m hk le_rfl (he.trans (he'.trans hpm.symm)),
      hqi l 0 hl (by omega) (he'.trans hq0.symm)⟩
  have hpa (k : Nat) (hk:k<m) : Adj (.inl (toGrid (p k))) (.inl (toGrid (p (k+1)))) := by
    have he : 991-(k+1)+1=991-k := by dsimp [m] at hk; omega
    have h := adj_symm (aux_route_adj (991-(k+1)) (by omega))
    simpa only [p,he] using h
  have hqa (k : Nat) (hk:k<n) : Adj (.inl (toGrid (q k))) (.inl (toGrid (q (k+1)))) :=
    left_route_adj _ _ _ _ ha ha' hb hb' (by decide) hk
  let Q := liftPath (m+n) (joinNat p q m)
    (joinNat_bounds p q m n hp hq) (joinNat_inj p q m n hpi hqi hcross) (joinNat_adj p q m n hpend hpa hqa)
  have hs : joinNat p q m 0=(500,950) := by simp [joinNat,p,aux_exact_endpoints]
  have hf : joinNat p q m (m+n)=westBoundary b 0 := by
    have hn:0<n := by
      have h := bend_bounds 480 y 0 (by decide)
      dsimp [n,routeLength]; omega
    rw [joinNat,if_neg (by omega),Nat.add_sub_cancel_left]
    exact route_end _ _ _ _ ha (by decide)
  have hpost : Adj (.inl (toGrid (joinNat p q m (m+n)))) (.inl (toGrid (westSpine b 0))) := by
    rw [hf]; exact west_spoke_adj b 0
  have hnew : ∀ i, Q.point i≠.inl (toGrid (westSpine b 0)) := by
    intro i he
    change Sum.inl (toGrid (joinNat p q m i.val))=Sum.inl (toGrid (westSpine b 0)) at he
    have hi:i.val≤m+n := by have hh:=i.isLt; change i.val<m+n+1 at hh; omega
    have hc := toGrid_inj_of_bounds (joinNat_bounds p q m n hp hq _ hi)
      (by simp [westSpine]; omega) (Sum.inl.inj he)
    by_cases hik:i.val≤m
    · rw [joinNat,if_pos hik] at hc
      have hm : Aux (p i.val) := auxPoint_mem _ (by omega)
      rw [hc] at hm
      exact aux_avoids_block a y ha ha' hb hb' _ hm (by simp [westSpine,a,y] <;> omega)
    · rw [joinNat,if_neg hik] at hc
      have hm : LeftRoute a y 0 (q (i.val-m)) := routePoint_mem _ _ _ _ _ ha (by decide) (by omega)
      have hh := route_bounds 480 a y 0 ha (by decide) _ hm
      change 101≤(q (i.val-m)).1 ∧ (q (i.val-m)).1≤a ∧ _ at hh
      rw [hc] at hh
      simp [westSpine,a] at hh
  let W := Q.appendOne _ hpost hnew
  rw [hs] at W
  exact W

def rightAuxToSpine (b : Block) :
    KPath (.inl (toGrid (500,950))) (.inl (toGrid (eastSpine b 6))) := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  let a:=blockX b
  let y:=blockY b
  let m:=964
  let n:=routeLength 481 (1000-(a+9)) y 6
  let p:=fun k=>auxPoint (991+k)
  let q:=rightPoint a y 6
  have hq0 : q 0=(899,487) := by simp [q,rightPoint,route_start,reflect]
  have hpend : p m=q 0 := by rw [hq0]; exact aux_exact_endpoints.2.1
  have hp (k : Nat) (hk:k≤m) : (p k).1≤1000 ∧ (p k).2≤1000 := aux_bounds _ (by dsimp [m] at hk; omega)
  have hq (k : Nat) (hk:k≤n) : (q k).1≤1000 ∧ (q k).2≤1000 :=
    right_route_bounds a y 6 k ha ha' hb hb' (by decide) hk
  have hpi (k l : Nat) (hk:k≤m) (hl:l≤m) (he:p k=p l) : k=l := by
    have he' := auxPoint_injective (991+k) (991+l) (by dsimp [m] at hk; omega) (by dsimp [m] at hl; omega) he
    omega
  have hqi (k l : Nat) (hk:k≤n) (hl:l≤n) (he:q k=q l) : k=l :=
    right_route_inj _ _ _ _ _ ha' (by decide) hk hl he
  have hcross (k l : Nat) (hk:k≤m) (hl:l≤n) (he:p k=q l) : k=m ∧ l=0 := by
    have hm : Aux (p k) := auxPoint_mem _ (by dsimp [m] at hk; omega)
    have hr : RightRoute a y 6 (q l) := right_route_point_mem _ _ _ _ ha' (by decide) hl
    obtain ⟨he',_⟩ := aux_right_intersection a y 6 ha ha' hb hb' (by decide) (q l) hr (he ▸ hm)
    have hpm : p m=(899,487) := hpend.trans hq0
    exact ⟨hpi k m hk le_rfl (he.trans (he'.trans hpm.symm)),
      hqi l 0 hl (by omega) (he'.trans hq0.symm)⟩
  have hpa (k : Nat) (hk:k<m) : Adj (.inl (toGrid (p k))) (.inl (toGrid (p (k+1)))) := by
    have h := aux_route_adj (991+k) (by dsimp [m] at hk; omega)
    simpa only [p,add_assoc] using h
  have hqa (k : Nat) (hk:k<n) : Adj (.inl (toGrid (q k))) (.inl (toGrid (q (k+1)))) :=
    right_unit_adj a y 6 ha ha' hb hb' (by decide)
      (right_route_point_mem _ _ _ _ ha' (by decide) (by omega))
      (right_route_point_mem _ _ _ _ ha' (by decide) (by omega))
      (right_route_step _ _ _ _ ha' (by decide) hk)
  let Q := liftPath (m+n) (joinNat p q m)
    (joinNat_bounds p q m n hp hq) (joinNat_inj p q m n hpi hqi hcross) (joinNat_adj p q m n hpend hpa hqa)
  have hs : joinNat p q m 0=(500,950) := by simp [joinNat,p,aux_exact_endpoints]
  have hf : joinNat p q m (m+n)=eastBoundary b 6 := by
    have hn:0<n := by
      have h := bend_bounds 481 y 6 (by decide)
      dsimp [n,routeLength]; omega
    rw [joinNat,if_neg (by omega),Nat.add_sub_cancel_left]
    change reflect (routePoint 481 (1000-(a+9)) y 6 n)=_
    rw [show n=routeLength 481 (1000-(a+9)) y 6 from rfl,route_end _ _ _ _ (by omega) (by decide)]
    apply Prod.ext <;> simp [reflect,eastBoundary,a,y] <;> omega
  have hpost : Adj (.inl (toGrid (joinNat p q m (m+n)))) (.inl (toGrid (eastSpine b 6))) := by
    rw [hf]; exact adj_symm (east_spoke_adj b 6)
  have hnew : ∀ i, Q.point i≠.inl (toGrid (eastSpine b 6)) := by
    intro i he
    change Sum.inl (toGrid (joinNat p q m i.val))=Sum.inl (toGrid (eastSpine b 6)) at he
    have hi:i.val≤m+n := by have hh:=i.isLt; change i.val<m+n+1 at hh; omega
    have hc := toGrid_inj_of_bounds (joinNat_bounds p q m n hp hq _ hi)
      (by simp [eastSpine]; omega) (Sum.inl.inj he)
    by_cases hik:i.val≤m
    · rw [joinNat,if_pos hik] at hc
      have hm : Aux (p i.val) := auxPoint_mem _ (by dsimp [m] at hik; omega)
      rw [hc] at hm
      exact aux_avoids_block a y ha ha' hb hb' _ hm (by simp [eastSpine,a,y]; omega)
    · rw [joinNat,if_neg hik] at hc
      have hm : RightRoute a y 6 (q (i.val-m)) := right_route_point_mem _ _ _ _ ha' (by decide) (by omega)
      have hh := route_bounds 481 (1000-(a+9)) y 6 (by omega) (by decide) _ hm
      change 101≤(reflect (q (i.val-m))).1 ∧ (reflect (q (i.val-m))).1≤1000-(a+9) ∧ _ at hh
      rw [hc] at hh
      simp [reflect,eastSpine,a] at hh
      omega
  let W := Q.appendOne _ hpost hnew
  rw [hs] at W
  exact W


#print axioms leftAuxToSpine
#print axioms rightAuxToSpine

end HananiTutteGenusThree.Grid
