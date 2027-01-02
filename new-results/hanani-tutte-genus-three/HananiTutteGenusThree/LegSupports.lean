import HananiTutteGenusThree.AllCombPaths

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-- Geometric support of a continued west leg: center, its exterior route,
and its unique comb-spine endpoint. -/
def WestLegSupport (b : Block) (j : Fin 7) (s : Fin 12) (v : KVertex) : Prop :=
  v=.inr (centerOf s) ∨ v=.inl (toGrid (westSpine b j.val)) ∨
  ∃ p : NatCoord, p.1≤1000 ∧ p.2≤1000 ∧ LeftRoute (blockX b) (blockY b) j.val p ∧ v=.inl (toGrid p)

def EastLegSupport (b : Block) (j : Fin 7) (s : Fin 12) (v : KVertex) : Prop :=
  v=.inr (centerOf s) ∨ v=.inl (toGrid (eastSpine b j.val)) ∨
  ∃ p : NatCoord, p.1≤1000 ∧ p.2≤1000 ∧ RightRoute (blockX b) (blockY b) j.val p ∧ v=.inl (toGrid p)

theorem leftStarPath_support (b : Block) (j : Fin 7) (s : Fin 12) (hport)
    (i : Fin ((leftStarPath b j s hport).length+1)) :
    WestLegSupport b j s ((leftStarPath b j s hport).point i) := by
  let n := routeLength 480 (blockX b) (blockY b) j.val
  have hi : i.val<n+3 := i.isLt
  change WestLegSupport b j s (if h:i.val≤n+1 then
    (if i.val=0 then .inr (centerOf s) else
      .inl (toGrid (routePoint 480 (blockX b) (blockY b) j.val (i.val-1))))
    else .inl (toGrid (westSpine b j.val)))
  split_ifs with h1 h2
  · exact .inl rfl
  · obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
    have hk : i.val-1≤n := by omega
    have h := left_route_bounds _ _ _ _ ha ha' hb hb' j.isLt hk
    exact .inr (.inr ⟨_,h.1,h.2,routePoint_mem _ _ _ _ _ ha j.isLt hk,rfl⟩)
  · exact .inr (.inl rfl)

theorem rightStarPath_support (b : Block) (j : Fin 7) (s : Fin 12) (hport)
    (i : Fin ((rightStarPath b j s hport).length+1)) :
    EastLegSupport b j s ((rightStarPath b j s hport).point i) := by
  let n := routeLength 481 (1000-(blockX b+9)) (blockY b) j.val
  have hi : i.val<n+3 := i.isLt
  change EastLegSupport b j s (if h:i.val≤n+1 then
    (if i.val=0 then .inr (centerOf s) else
      .inl (toGrid (rightPoint (blockX b) (blockY b) j.val (i.val-1))))
    else .inl (toGrid (eastSpine b j.val)))
  split_ifs with h1 h2
  · exact .inl rfl
  · obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
    have hk : i.val-1≤n := by omega
    have h := right_route_bounds _ _ _ _ ha ha' hb hb' j.isLt hk
    exact .inr (.inr ⟨_,h.1,h.2,right_route_point_mem _ _ _ _ ha' j.isLt hk,rfl⟩)
  · exact .inr (.inl rfl)

theorem west_support_intersection (b : Block) (j k : Fin 7) (s t : Fin 12) (hne:j≠k)
    (v : KVertex) (h:WestLegSupport b j s v) (h':WestLegSupport b k t v) :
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
    | have hh := toGrid_inj_of_bounds (by simp [westSpine]; omega) (by simp [westSpine]; omega) (Sum.inl.inj (h.symm.trans h'))
      have hx := congrArg Prod.snd hh
      simp [westSpine] at hx
      exact False.elim (hne (Fin.ext hx))
    | have hh := toGrid_inj_of_bounds (by simp [westSpine]; omega) ⟨hqx,hqy⟩ (Sum.inl.inj (h.symm.trans he'))
      have hbnd := route_bounds 480 (blockX b) (blockY b) k.val ha k.isLt q hq
      rw [←hh] at hbnd
      simp [westSpine] at hbnd
    | have hh := toGrid_inj_of_bounds ⟨hpx,hpy⟩ (by simp [westSpine]; omega) (Sum.inl.inj (he.symm.trans h'))
      have hbnd := route_bounds 480 (blockX b) (blockY b) j.val ha j.isLt p hp
      rw [hh] at hbnd
      simp [westSpine] at hbnd
    | have hh := toGrid_inj_of_bounds ⟨hpx,hpy⟩ ⟨hqx,hqy⟩ (Sum.inl.inj (he.symm.trans he'))
      exact False.elim (routes_disjoint _ _ _ _ _ j.isLt k.isLt (fun he=>hne (Fin.ext he)) q (hh ▸ hp) hq)

#print axioms leftStarPath_support
#print axioms rightStarPath_support
#print axioms west_support_intersection
end HananiTutteGenusThree.Grid
