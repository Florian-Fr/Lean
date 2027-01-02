import HananiTutteGenusThree.StarPaths

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.deprecated false

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

def joinNat (p q : Nat→NatCoord) (m k : Nat) : NatCoord :=
  if k≤m then p k else q (k-m)

theorem joinNat_bounds (p q : Nat→NatCoord) (m n : Nat)
    (hp:∀ k≤m,(p k).1≤1000 ∧ (p k).2≤1000)
    (hq:∀ k≤n,(q k).1≤1000 ∧ (q k).2≤1000) :
    ∀ k≤m+n,(joinNat p q m k).1≤1000 ∧ (joinNat p q m k).2≤1000 := by
  intro k hk
  unfold joinNat
  split_ifs with h
  · exact hp k h
  · exact hq (k-m) (by omega)

theorem joinNat_inj (p q : Nat→NatCoord) (m n : Nat)
    (hp:∀ k l,k≤m→l≤m→p k=p l→k=l)
    (hq:∀ k l,k≤n→l≤n→q k=q l→k=l)
    (hcross:∀ k l,k≤m→l≤n→p k=q l→k=m ∧ l=0) :
    ∀ k l,k≤m+n→l≤m+n→joinNat p q m k=joinNat p q m l→k=l := by
  intro k l hk hl he
  by_cases h1:k≤m <;> by_cases h2:l≤m <;> simp [joinNat,h1,h2] at he
  · exact hp k l h1 h2 he
  · have h := hcross k (l-m) h1 (by omega) he
    omega
  · have h := hcross l (k-m) h2 (by omega) he.symm
    omega
  · have h := hq (k-m) (l-m) (by omega) (by omega) he
    omega

theorem joinNat_adj (p q : Nat→NatCoord) (m n : Nat)
    (hend:p m=q 0)
    (hp:∀ k<m,Adj (.inl (toGrid (p k))) (.inl (toGrid (p (k+1)))))
    (hq:∀ k<n,Adj (.inl (toGrid (q k))) (.inl (toGrid (q (k+1))))) :
    ∀ k<m+n,Adj (.inl (toGrid (joinNat p q m k))) (.inl (toGrid (joinNat p q m (k+1)))) := by
  intro k hk
  unfold joinNat
  split_ifs with h1 h2
  · exact hp k (by omega)
  · have he:k=m := by omega
    subst k
    rw [show m+1-m=1 from by omega,hend]
    exact hq 0 (by omega)
  · omega
  · have he : k+1-m=k-m+1 := by omega
    rw [he]
    exact hq (k-m) (by omega)

theorem aux_bounds (k : Nat) (hk:k≤1955) :
    (auxPoint k).1≤1000 ∧ (auxPoint k).2≤1000 := by
  have h := auxPoint_mem k hk
  rcases h with h|h|h|h|h|h|h <;> omega

/-- Left half of the auxiliary connector followed by its reserved west route,
as an explicit simple path with exact endpoint coordinates. -/
def leftAuxToBoundary (b : Block) :
    KPath (.inl (toGrid (500,950))) (.inl (toGrid (westBoundary b 0))) := by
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
  rw [hs,hf] at Q
  exact Q

def rightAuxToBoundary (b : Block) :
    KPath (.inl (toGrid (500,950))) (.inl (toGrid (eastBoundary b 6))) := by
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
  rw [hs,hf] at Q
  exact Q

#print axioms leftAuxToBoundary
#print axioms rightAuxToBoundary
end HananiTutteGenusThree.Grid
