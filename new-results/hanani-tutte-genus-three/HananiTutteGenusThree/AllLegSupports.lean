import HananiTutteGenusThree.LegSupports

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem east_support_intersection (b : Block) (j k : Fin 7) (s t : Fin 12) (hne:j≠k)
    (v : KVertex) (h:EastLegSupport b j s v) (h':EastLegSupport b k t v) :
    v=.inr (centerOf s) ∧ v=.inr (centerOf t) := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  rcases h with h|h|⟨p,hpx,hpy,hp,he⟩ <;> rcases h' with h'|h'|⟨q,hqx,hqy,hq,he'⟩
  · exact ⟨h,h'⟩
  all_goals
    first
    | exact False.elim (Sum.inr_ne_inl (h.symm.trans h'))
    | exact False.elim (Sum.inr_ne_inl (h.symm.trans he'))
    | exact False.elim (Sum.inl_ne_inr (h.symm.trans h'))
    | exact False.elim (Sum.inl_ne_inr (he.symm.trans h'))
    | have hh := toGrid_inj_of_bounds (by simp [eastSpine]; omega) (by simp [eastSpine]; omega) (Sum.inl.inj (h.symm.trans h'))
      have hx := congrArg Prod.snd hh
      simp [eastSpine] at hx
      exact False.elim (hne (Fin.ext hx))
    | have hh := toGrid_inj_of_bounds (by simp [eastSpine]; omega) ⟨hqx,hqy⟩ (Sum.inl.inj (h.symm.trans he'))
      have hbnd := route_bounds 481 (1000-(blockX b+9)) (blockY b) k.val (by omega) k.isLt (reflect q) hq
      rw [←hh] at hbnd
      simp [reflect,eastSpine] at hbnd
      omega
    | have hh := toGrid_inj_of_bounds ⟨hpx,hpy⟩ (by simp [eastSpine]; omega) (Sum.inl.inj (he.symm.trans h'))
      have hbnd := route_bounds 481 (1000-(blockX b+9)) (blockY b) j.val (by omega) j.isLt (reflect p) hp
      rw [hh] at hbnd
      simp [reflect,eastSpine] at hbnd
      omega
    | have hh := toGrid_inj_of_bounds ⟨hpx,hpy⟩ ⟨hqx,hqy⟩ (Sum.inl.inj (he.symm.trans he'))
      exact False.elim (routes_disjoint _ _ _ _ _ j.isLt k.isLt (fun he=>hne (Fin.ext he)) (reflect q) (hh ▸ hp) hq)

theorem west_east_support_intersection (b : Block) (j k : Fin 7) (s t : Fin 12)
    (v : KVertex) (h:WestLegSupport b j s v) (h':EastLegSupport b k t v) :
    v=.inr (centerOf s) ∧ v=.inr (centerOf t) := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  rcases h with h|h|⟨p,hpx,hpy,hp,he⟩ <;> rcases h' with h'|h'|⟨q,hqx,hqy,hq,he'⟩
  · exact ⟨h,h'⟩
  all_goals
    first
    | exact False.elim (Sum.inr_ne_inl (h.symm.trans h'))
    | exact False.elim (Sum.inr_ne_inl (h.symm.trans he'))
    | exact False.elim (Sum.inl_ne_inr (h.symm.trans h'))
    | exact False.elim (Sum.inl_ne_inr (he.symm.trans h'))
    | have hh := toGrid_inj_of_bounds (by simp [westSpine]; omega) (by simp [eastSpine]; omega) (Sum.inl.inj (h.symm.trans h'))
      have hx := congrArg Prod.fst hh
      simp [westSpine,eastSpine] at hx
    | have hh := toGrid_inj_of_bounds (by simp [westSpine]; omega) ⟨hqx,hqy⟩ (Sum.inl.inj (h.symm.trans he'))
      have hbnd := route_bounds 481 (1000-(blockX b+9)) (blockY b) k.val (by omega) k.isLt (reflect q) hq
      rw [←hh] at hbnd
      simp [reflect,westSpine] at hbnd
      omega
    | have hh := toGrid_inj_of_bounds ⟨hpx,hpy⟩ (by simp [eastSpine]; omega) (Sum.inl.inj (he.symm.trans h'))
      have hbnd := route_bounds 480 (blockX b) (blockY b) j.val ha j.isLt p hp
      rw [hh] at hbnd
      simp [eastSpine] at hbnd
    | have hh := toGrid_inj_of_bounds ⟨hpx,hpy⟩ ⟨hqx,hqy⟩ (Sum.inl.inj (he.symm.trans he'))
      exact False.elim (left_right_disjoint _ _ _ _ ha ha' j.isLt k.isLt q (hh ▸ hp) hq)

def WestAuxSupport (b : Block) (v : KVertex) : Prop :=
  v=.inl (toGrid (westSpine b 0)) ∨
  (∃ p : NatCoord, p.1≤1000 ∧ p.2≤1000 ∧ LeftRoute (blockX b) (blockY b) 0 p ∧ v=.inl (toGrid p)) ∨
  ∃ k≤991, v=.inl (toGrid (auxPoint k))

def EastAuxSupport (b : Block) (v : KVertex) : Prop :=
  v=.inl (toGrid (eastSpine b 6)) ∨
  (∃ p : NatCoord, p.1≤1000 ∧ p.2≤1000 ∧ RightRoute (blockX b) (blockY b) 6 p ∧ v=.inl (toGrid p)) ∨
  ∃ k, 991≤k ∧ k≤1955 ∧ v=.inl (toGrid (auxPoint k))

theorem leftAuxToSpine_support (b : Block) (i : Fin ((leftAuxToSpine b).length+1)) :
    WestAuxSupport b ((leftAuxToSpine b).point i) := by
  let n:=routeLength 480 (blockX b) (blockY b) 0
  have hi : i.val<991+n+2 := i.isLt
  change WestAuxSupport b (if h:i.val≤991+n then
    .inl (toGrid (joinNat (fun k=>auxPoint (991-k)) (routePoint 480 (blockX b) (blockY b) 0) 991 i.val))
    else .inl (toGrid (westSpine b 0)))
  split_ifs with h
  · unfold joinNat
    split_ifs with h'
    · exact .inr (.inr ⟨991-i.val,by omega,rfl⟩)
    · obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
      have hk:i.val-991≤n := by omega
      have hh := left_route_bounds _ _ _ _ ha ha' hb hb' (by decide) hk
      exact .inr (.inl ⟨_,hh.1,hh.2,routePoint_mem _ _ _ _ _ ha (by decide) hk,rfl⟩)
  · exact .inl rfl

theorem rightAuxToSpine_support (b : Block) (i : Fin ((rightAuxToSpine b).length+1)) :
    EastAuxSupport b ((rightAuxToSpine b).point i) := by
  let n:=routeLength 481 (1000-(blockX b+9)) (blockY b) 6
  have hi : i.val<964+n+2 := i.isLt
  change EastAuxSupport b (if h:i.val≤964+n then
    .inl (toGrid (joinNat (fun k=>auxPoint (991+k)) (rightPoint (blockX b) (blockY b) 6) 964 i.val))
    else .inl (toGrid (eastSpine b 6)))
  split_ifs with h
  · unfold joinNat
    split_ifs with h'
    · exact .inr (.inr ⟨991+i.val,by omega,by omega,rfl⟩)
    · obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
      have hk:i.val-964≤n := by omega
      have hh := right_route_bounds _ _ _ _ ha ha' hb hb' (by decide) hk
      exact .inr (.inl ⟨_,hh.1,hh.2,right_route_point_mem _ _ _ _ ha' (by decide) hk,rfl⟩)
  · exact .inl rfl

#print axioms east_support_intersection
#print axioms west_east_support_intersection
#print axioms leftAuxToSpine_support
#print axioms rightAuxToSpine_support
end HananiTutteGenusThree.Grid
