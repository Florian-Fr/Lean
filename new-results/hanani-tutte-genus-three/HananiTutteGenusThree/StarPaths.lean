import HananiTutteGenusThree.PathExtend

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

/-- For each original star port, its exterior route terminates at the
corresponding comb spine vertex, including the star edge and last spoke. -/
def leftStarPath (b : Block) (j : Fin 7) (s : Fin 12)
    (hport:port s=toGrid (101,480+j.val)) :
    KPath (.inr (centerOf s)) (.inl (toGrid (westSpine b j.val))) := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  let a := blockX b
  let y := blockY b
  let n := routeLength 480 a y j.val
  let p := routePoint 480 a y j.val
  let P := liftPath n p (fun k hk=>left_route_bounds a y j.val k ha ha' hb hb' j.isLt hk)
    (fun k l hk hl h=>routePoint_injective 480 a y j.val k l ha j.isLt hk hl h)
    (fun k hk=>left_route_adj a y j.val k ha ha' hb hb' j.isLt hk)
  have hstart : p 0=(101,480+j.val) := route_start _ _ _ _
  have hfinish : p n=westBoundary b j.val := route_end _ _ _ _ ha j.isLt
  have hpre : Adj (.inr (centerOf s)) (.inl (toGrid (p 0))) := by
    rw [hstart,←hport]
    exact star_edge s
  let P' := P.prependOne (.inr (centerOf s)) hpre (by
    intro i h
    change Sum.inl (toGrid (p i.val))=Sum.inr (centerOf s) at h
    contradiction)
  have hpost : Adj (.inl (toGrid (p n))) (.inl (toGrid (westSpine b j.val))) := by
    rw [hfinish]
    exact west_spoke_adj b j
  apply P'.appendOne _ hpost
  intro i h
  change (if i.val=0 then Sum.inr (centerOf s) else
    Sum.inl (toGrid (p (i.val-1))))=Sum.inl (toGrid (westSpine b j.val)) at h
  split_ifs at h with hi
  have hk : i.val-1≤n := by
    have hi' := i.isLt
    change i.val<n+2 at hi'
    omega
  have hcoord := toGrid_inj_of_bounds
    (left_route_bounds a y j.val _ ha ha' hb hb' j.isLt hk)
    (by simp [westSpine]; omega) (Sum.inl.inj h)
  have hm := routePoint_mem 480 a y j.val (i.val-1) ha j.isLt hk
  have hd := route_bounds 480 a y j.val ha j.isLt _ hm
  change p (i.val-1)=westSpine b j.val at hcoord
  have he := congrArg Prod.fst hcoord
  simp [westSpine] at he
  change 101≤(p (i.val-1)).1 ∧ (p (i.val-1)).1≤a ∧ _ at hd
  dsimp [a] at hd
  omega

def rightStarPath (b : Block) (j : Fin 7) (s : Fin 12)
    (hport:port s=toGrid (899,481+j.val)) :
    KPath (.inr (centerOf s)) (.inl (toGrid (eastSpine b j.val))) := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  let a := blockX b
  let y := blockY b
  let n := routeLength 481 (1000-(a+9)) y j.val
  let p := rightPoint a y j.val
  let P := liftPath n p (fun k hk=>right_route_bounds a y j.val k ha ha' hb hb' j.isLt hk)
    (fun k l hk hl h=>right_route_inj a y j.val k l ha' j.isLt hk hl h)
    (fun k hk=>right_unit_adj a y j.val ha ha' hb hb' j.isLt
      (right_route_point_mem a y j.val k ha' j.isLt (by omega))
      (right_route_point_mem a y j.val (k+1) ha' j.isLt (by omega))
      (right_route_step a y j.val k ha' j.isLt hk))
  have hstart : p 0=(899,481+j.val) := by
    change reflect (routePoint 481 (1000-(a+9)) y j.val 0)=_
    rw [route_start]
    rfl
  have hfinish : p n=eastBoundary b j.val := by
    change reflect (routePoint 481 (1000-(a+9)) y j.val n)=_
    rw [show n=routeLength 481 (1000-(a+9)) y j.val from rfl,route_end _ _ _ _ (by omega) j.isLt]
    apply Prod.ext <;> simp [reflect,eastBoundary,a,y] <;> omega
  have hpre : Adj (.inr (centerOf s)) (.inl (toGrid (p 0))) := by
    rw [hstart,←hport]
    exact star_edge s
  let P' := P.prependOne (.inr (centerOf s)) hpre (by
    intro i h
    change Sum.inl (toGrid (p i.val))=Sum.inr (centerOf s) at h
    contradiction)
  have hpost : Adj (.inl (toGrid (p n))) (.inl (toGrid (eastSpine b j.val))) := by
    rw [hfinish]
    exact adj_symm (east_spoke_adj b j)
  apply P'.appendOne _ hpost
  intro i h
  change (if i.val=0 then Sum.inr (centerOf s) else
    Sum.inl (toGrid (p (i.val-1))))=Sum.inl (toGrid (eastSpine b j.val)) at h
  split_ifs at h with hi
  have hk : i.val-1≤n := by
    have hi' := i.isLt
    change i.val<n+2 at hi'
    omega
  have hcoord := toGrid_inj_of_bounds
    (right_route_bounds a y j.val _ ha ha' hb hb' j.isLt hk)
    (by simp [eastSpine]; omega) (Sum.inl.inj h)
  have hm := right_route_point_mem a y j.val (i.val-1) ha' j.isLt hk
  have hd := route_bounds 481 (1000-(a+9)) y j.val (by omega) j.isLt _ hm
  change p (i.val-1)=eastSpine b j.val at hcoord
  change 101≤(reflect (p (i.val-1))).1 ∧ (reflect (p (i.val-1))).1≤1000-(a+9) ∧ _ at hd
  rw [hcoord] at hd
  simp [reflect,eastSpine,a] at hd
  omega

/-- Exact association between the twelve labelled ports and the assigned
comb-spine positions. The reserved exterior paths take the remaining ports. -/
def leftPortIdx (s : Fin 12) : Fin 7 := ⟨if s.val%4=0 then 6-s.val/4 else 3-s.val/4,by split_ifs <;> omega⟩
def rightPortIdx (s : Fin 12) : Fin 7 := ⟨if s.val%4=2 then s.val/4 else 3+s.val/4,by split_ifs <;> omega⟩

theorem leftPort_exact (s : Fin 12) (h:s.val%4<2) :
    port s=toGrid (101,480+(leftPortIdx s).val) := by
  have hh : ∀ s:Fin 12,s.val%4<2→port s=toGrid (101,480+(leftPortIdx s).val) := by decide
  exact hh s h

theorem rightPort_exact (s : Fin 12) (h:2≤s.val%4) :
    port s=toGrid (899,481+(rightPortIdx s).val) := by
  have hh : ∀ s:Fin 12,2≤s.val%4→port s=toGrid (899,481+(rightPortIdx s).val) := by decide
  exact hh s h

def continuedStarLeg (b : Block) (s : Fin 12) :
    KPath (.inr (centerOf s)) (.inl (toGrid
      (if s.val%4<2 then westSpine b (leftPortIdx s).val else eastSpine b (rightPortIdx s).val))) := by
  split_ifs with h
  · exact leftStarPath b _ s (leftPort_exact s h)
  · exact rightStarPath b _ s (rightPort_exact s (by omega))

#print axioms continuedStarLeg
end HananiTutteGenusThree.Grid
