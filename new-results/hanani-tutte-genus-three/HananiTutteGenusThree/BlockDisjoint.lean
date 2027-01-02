import HananiTutteGenusThree.ExteriorDisjoint

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

def StrictBlock (b : Block) (p : NatCoord) : Prop :=
  blockX b+1≤p.1 ∧ p.1≤blockX b+8 ∧ blockY b+1≤p.2 ∧ p.2≤blockY b+8

theorem strict_bounds (b : Block) (p : NatCoord) (h:StrictBlock b p) :
    p.1≤1000 ∧ p.2≤1000 := by have hh:=block_bounds b; unfold StrictBlock at h; omega

theorem star_support_inside_block (b : Block) (s : Fin 12) (p : NatCoord)
    (hp:StrictBlock b p) (h:StarSupport b s (.inl (toGrid p))) :
    p=if s.val%4<2 then westSpine b (leftPortIdx s).val else eastSpine b (rightPortIdx s).val := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  have hp' := strict_bounds b p hp
  unfold StrictBlock at hp
  unfold StarSupport at h
  split_ifs at h ⊢ with hs
  · rcases h with h|h|⟨q,hqx,hqy,hq,he⟩
    · contradiction
    · exact toGrid_inj_of_bounds hp' (by simp [westSpine]; omega) (Sum.inl.inj h)
    · have hh := toGrid_inj_of_bounds hp' ⟨hqx,hqy⟩ (Sum.inl.inj he)
      have hd := route_bounds 480 (blockX b) (blockY b) (leftPortIdx s).val ha (leftPortIdx s).isLt q hq
      rw [←hh] at hd
      omega
  · rcases h with h|h|⟨q,hqx,hqy,hq,he⟩
    · contradiction
    · exact toGrid_inj_of_bounds hp' (by simp [eastSpine]; omega) (Sum.inl.inj h)
    · have hh := toGrid_inj_of_bounds hp' ⟨hqx,hqy⟩ (Sum.inl.inj he)
      have hd := route_bounds 481 (1000-(blockX b+9)) (blockY b) (rightPortIdx s).val (by omega) (rightPortIdx s).isLt (reflect q) hq
      rw [←hh] at hd
      simp [reflect] at hd
      omega

theorem west_aux_support_inside_block (b : Block) (p : NatCoord) (hp:StrictBlock b p)
    (h:WestAuxSupport b (.inl (toGrid p))) : p=westSpine b 0 := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  have hp' := strict_bounds b p hp
  unfold StrictBlock at hp
  rcases h with h|⟨q,hqx,hqy,hq,he⟩|⟨k,hk,he⟩
  · exact toGrid_inj_of_bounds hp' (by simp [westSpine]; omega) (Sum.inl.inj h)
  · have hh := toGrid_inj_of_bounds hp' ⟨hqx,hqy⟩ (Sum.inl.inj he)
    have hd := route_bounds 480 (blockX b) (blockY b) 0 ha (by decide) q hq
    rw [←hh] at hd
    omega
  · have hh := toGrid_inj_of_bounds hp' (aux_bounds k (by omega)) (Sum.inl.inj he)
    have hm := auxPoint_mem k (by omega)
    rw [←hh] at hm
    exact False.elim (aux_avoids_block _ _ ha ha' hb hb' p hm (by omega))

theorem east_aux_support_inside_block (b : Block) (p : NatCoord) (hp:StrictBlock b p)
    (h:EastAuxSupport b (.inl (toGrid p))) : p=eastSpine b 6 := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  have hp' := strict_bounds b p hp
  unfold StrictBlock at hp
  rcases h with h|⟨q,hqx,hqy,hq,he⟩|⟨k,hk,hk',he⟩
  · exact toGrid_inj_of_bounds hp' (by simp [eastSpine]; omega) (Sum.inl.inj h)
  · have hh := toGrid_inj_of_bounds hp' ⟨hqx,hqy⟩ (Sum.inl.inj he)
    have hd := route_bounds 481 (1000-(blockX b+9)) (blockY b) 6 (by omega) (by decide) (reflect q) hq
    rw [←hh] at hd
    simp [reflect] at hd
    omega
  · have hh := toGrid_inj_of_bounds hp' (aux_bounds k hk') (Sum.inl.inj he)
    have hm := auxPoint_mem k hk'
    rw [←hh] at hm
    exact False.elim (aux_avoids_block _ _ ha ha' hb hb' p hm (by omega))

/-- Every actual continued west or east star leg can meet the strict interior
of the block only at its finish index. -/
theorem west_star_path_inside_only_finish (b : Block) (s : Fin 12) (h:s.val%4<2)
    (i : Fin ((leftStarPath b (leftPortIdx s) s (leftPort_exact s h)).length+1))
    (p : NatCoord) (hp:StrictBlock b p)
    (he:(leftStarPath b (leftPortIdx s) s (leftPort_exact s h)).point i=.inl (toGrid p)) :
    i.val=(leftStarPath b (leftPortIdx s) s (leftPort_exact s h)).length := by
  let P := leftStarPath b (leftPortIdx s) s (leftPort_exact s h)
  have hs := leftStarPath_support b (leftPortIdx s) s (leftPort_exact s h) i
  rw [he] at hs
  have hh := star_support_inside_block b s p hp (by simpa [StarSupport,h] using hs)
  simp [h] at hh
  have hfinish : P.point i=P.point ⟨P.length,by omega⟩ := by rw [P.finish,he,hh]
  exact congrArg Fin.val (P.inj hfinish)

theorem east_star_path_inside_only_finish (b : Block) (s : Fin 12) (h:2≤s.val%4)
    (i : Fin ((rightStarPath b (rightPortIdx s) s (rightPort_exact s h)).length+1))
    (p : NatCoord) (hp:StrictBlock b p)
    (he:(rightStarPath b (rightPortIdx s) s (rightPort_exact s h)).point i=.inl (toGrid p)) :
    i.val=(rightStarPath b (rightPortIdx s) s (rightPort_exact s h)).length := by
  let P := rightStarPath b (rightPortIdx s) s (rightPort_exact s h)
  have hs := rightStarPath_support b (rightPortIdx s) s (rightPort_exact s h) i
  rw [he] at hs
  have hn : ¬s.val%4<2 := by omega
  have hh := star_support_inside_block b s p hp (by simpa [StarSupport,hn] using hs)
  simp [hn] at hh
  have hfinish : P.point i=P.point ⟨P.length,by omega⟩ := by rw [P.finish,he,hh]
  exact congrArg Fin.val (P.inj hfinish)

theorem west_aux_path_inside_only_finish (b : Block)
    (i : Fin ((leftAuxToSpine b).length+1)) (p : NatCoord) (hp:StrictBlock b p)
    (he:(leftAuxToSpine b).point i=.inl (toGrid p)) :
    i.val=(leftAuxToSpine b).length := by
  let P := leftAuxToSpine b
  have h := leftAuxToSpine_support b i
  rw [he] at h
  have hh := west_aux_support_inside_block b p hp h
  have hfinish : P.point i=P.point ⟨P.length,by omega⟩ := by rw [P.finish,he,hh]
  exact congrArg Fin.val (P.inj hfinish)

theorem east_aux_path_inside_only_finish (b : Block)
    (i : Fin ((rightAuxToSpine b).length+1)) (p : NatCoord) (hp:StrictBlock b p)
    (he:(rightAuxToSpine b).point i=.inl (toGrid p)) :
    i.val=(rightAuxToSpine b).length := by
  let P := rightAuxToSpine b
  have h := rightAuxToSpine_support b i
  rw [he] at h
  have hh := east_aux_support_inside_block b p hp h
  have hfinish : P.point i=P.point ⟨P.length,by omega⟩ := by rw [P.finish,he,hh]
  exact congrArg Fin.val (P.inj hfinish)

#print axioms west_star_path_inside_only_finish
#print axioms east_star_path_inside_only_finish
#print axioms west_aux_path_inside_only_finish
#print axioms east_aux_path_inside_only_finish
end HananiTutteGenusThree.Grid
