import HananiTutteGenusThree.AllLegSupports

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

theorem aux_ne_west_spine (b : Block) (k : Nat) (hk:k≤1955) (j : Fin 7) :
    toGrid (auxPoint k)≠toGrid (westSpine b j.val) := by
  intro h
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  have he := toGrid_inj_of_bounds (aux_bounds k hk) (by simp [westSpine]; omega) h
  have hA := auxPoint_mem k hk
  rw [he] at hA
  exact aux_avoids_block _ _ ha ha' hb hb' _ hA (by simp [westSpine]; omega)

theorem aux_ne_east_spine (b : Block) (k : Nat) (hk:k≤1955) (j : Fin 7) :
    toGrid (auxPoint k)≠toGrid (eastSpine b j.val) := by
  intro h
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  have he := toGrid_inj_of_bounds (aux_bounds k hk) (by simp [eastSpine]; omega) h
  have hA := auxPoint_mem k hk
  rw [he] at hA
  exact aux_avoids_block _ _ ha ha' hb hb' _ hA (by simp [eastSpine]; omega)

theorem aux_grid_not_west_star (b : Block) (k : Nat) (hk:k≤1955)
    (j : Fin 7) (hj:j≠0) (s : Fin 12)
    (h:WestLegSupport b j s (.inl (toGrid (auxPoint k)))) : False := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  rcases h with h|h|⟨p,hpx,hpy,hp,he⟩
  · contradiction
  · exact aux_ne_west_spine b k hk j (Sum.inl.inj h)
  · have he' := toGrid_inj_of_bounds (aux_bounds k hk) ⟨hpx,hpy⟩ (Sum.inl.inj he)
    have hm : Aux p := he' ▸ auxPoint_mem k hk
    exact hj (Fin.ext (aux_left_intersection _ _ _ ha ha' hb hb' j.isLt p hp hm).2)

theorem aux_grid_not_east_star (b : Block) (k : Nat) (hk:k≤1955)
    (j : Fin 7) (hj:j≠6) (s : Fin 12)
    (h:EastLegSupport b j s (.inl (toGrid (auxPoint k)))) : False := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  rcases h with h|h|⟨p,hpx,hpy,hp,he⟩
  · contradiction
  · exact aux_ne_east_spine b k hk j (Sum.inl.inj h)
  · have he' := toGrid_inj_of_bounds (aux_bounds k hk) ⟨hpx,hpy⟩ (Sum.inl.inj he)
    have hm : Aux p := he' ▸ auxPoint_mem k hk
    exact hj (Fin.ext (aux_right_intersection _ _ _ ha ha' hb hb' j.isLt p hp hm).2)

theorem west_aux_not_west_star (b : Block) (v : KVertex) (j : Fin 7) (hj:j≠0)
    (s : Fin 12) (h:WestAuxSupport b v) (h':WestLegSupport b j s v) : False := by
  rcases h with h|h|⟨k,hk,he⟩
  · have hi := west_support_intersection b 0 j 0 s hj.symm v (.inr (.inl h)) h'
    exact Sum.inl_ne_inr (h.symm.trans hi.1)
  · obtain ⟨p,hpx,hpy,hp,he⟩ := h
    have hi := west_support_intersection b 0 j 0 s hj.symm v (.inr (.inr ⟨p,hpx,hpy,hp,he⟩)) h'
    exact Sum.inl_ne_inr (he.symm.trans hi.1)
  · rw [he] at h'
    exact aux_grid_not_west_star b k (by omega) j hj s h'

theorem west_aux_not_east_star (b : Block) (v : KVertex) (j : Fin 7) (hj:j≠6)
    (s : Fin 12) (h:WestAuxSupport b v) (h':EastLegSupport b j s v) : False := by
  rcases h with h|h|⟨k,hk,he⟩
  · have hi := west_east_support_intersection b 0 j 0 s v (.inr (.inl h)) h'
    exact Sum.inl_ne_inr (h.symm.trans hi.1)
  · obtain ⟨p,hpx,hpy,hp,he⟩ := h
    have hi := west_east_support_intersection b 0 j 0 s v (.inr (.inr ⟨p,hpx,hpy,hp,he⟩)) h'
    exact Sum.inl_ne_inr (he.symm.trans hi.1)
  · rw [he] at h'
    exact aux_grid_not_east_star b k (by omega) j hj s h'

theorem east_aux_not_west_star (b : Block) (v : KVertex) (j : Fin 7) (hj:j≠0)
    (s : Fin 12) (h:EastAuxSupport b v) (h':WestLegSupport b j s v) : False := by
  rcases h with h|h|⟨k,hk,hk',he⟩
  · have hi := west_east_support_intersection b j 6 s 0 v h' (.inr (.inl h))
    exact Sum.inl_ne_inr (h.symm.trans hi.2)
  · obtain ⟨p,hpx,hpy,hp,he⟩ := h
    have hi := west_east_support_intersection b j 6 s 0 v h' (.inr (.inr ⟨p,hpx,hpy,hp,he⟩))
    exact Sum.inl_ne_inr (he.symm.trans hi.2)
  · rw [he] at h'
    exact aux_grid_not_west_star b k hk' j hj s h'

theorem east_aux_not_east_star (b : Block) (v : KVertex) (j : Fin 7) (hj:j≠6)
    (s : Fin 12) (h:EastAuxSupport b v) (h':EastLegSupport b j s v) : False := by
  rcases h with h|h|⟨k,hk,hk',he⟩
  · have hi := east_support_intersection b 6 j 0 s hj.symm v (.inr (.inl h)) h'
    exact Sum.inl_ne_inr (h.symm.trans hi.1)
  · obtain ⟨p,hpx,hpy,hp,he⟩ := h
    have hi := east_support_intersection b 6 j 0 s hj.symm v (.inr (.inr ⟨p,hpx,hpy,hp,he⟩)) h'
    exact Sum.inl_ne_inr (he.symm.trans hi.1)
  · rw [he] at h'
    exact aux_grid_not_east_star b k hk' j hj s h'

/-- The two reserved connector legs meet precisely at the distinguished
vertex x. Their exterior route portions and spine points are disjoint. -/
theorem aux_support_intersection (b : Block) (v : KVertex)
    (h:WestAuxSupport b v) (h':EastAuxSupport b v) : v=.inl (toGrid (500,950)) := by
  obtain ⟨ha,ha',hb,hb'⟩ := block_bounds b
  rcases h with h|h|⟨k,hk,he⟩ <;> rcases h' with h'|h'|⟨l,hl,hl',he'⟩
  · exact False.elim (Sum.inl_ne_inr (h.symm.trans
      (west_east_support_intersection b 0 6 0 0 v (.inr (.inl h)) (.inr (.inl h'))).1))
  · exact False.elim (Sum.inl_ne_inr (h.symm.trans
      (west_east_support_intersection b 0 6 0 0 v (.inr (.inl h)) (.inr (.inr h'))).1))
  · exact False.elim (aux_ne_west_spine b l hl' 0 (Sum.inl.inj (he'.symm.trans h)))
  · obtain ⟨p,hpx,hpy,hp,he⟩ := h
    exact False.elim (Sum.inl_ne_inr (he.symm.trans
      (west_east_support_intersection b 0 6 0 0 v (.inr (.inr ⟨p,hpx,hpy,hp,he⟩)) (.inr (.inl h'))).1))
  · obtain ⟨p,hpx,hpy,hp,he⟩ := h
    exact False.elim (Sum.inl_ne_inr (he.symm.trans
      (west_east_support_intersection b 0 6 0 0 v (.inr (.inr ⟨p,hpx,hpy,hp,he⟩)) (.inr (.inr h'))).1))
  · obtain ⟨p,hpx,hpy,hp,he⟩ := h
    have hc := toGrid_inj_of_bounds (aux_bounds l hl') ⟨hpx,hpy⟩ (Sum.inl.inj (he'.symm.trans he))
    have hm : Aux p := hc ▸ auxPoint_mem l hl'
    have hh := (aux_left_intersection _ _ 0 ha ha' hb hb' (by decide) p hp hm).1
    have heq : auxPoint l=auxPoint 0 := hc.trans (hh.trans aux_exact_endpoints.1.symm)
    have hn := auxPoint_injective l 0 hl' (by decide) heq
    omega
  · exact False.elim (aux_ne_east_spine b k (by omega) 6 (Sum.inl.inj (he.symm.trans h')))
  · obtain ⟨p,hpx,hpy,hp,he'⟩ := h'
    have hc := toGrid_inj_of_bounds (aux_bounds k (by omega)) ⟨hpx,hpy⟩ (Sum.inl.inj (he.symm.trans he'))
    have hm : Aux p := hc ▸ auxPoint_mem k (by omega)
    have hh := (aux_right_intersection _ _ 6 ha ha' hb hb' (by decide) p hp hm).1
    have heq : auxPoint k=auxPoint 1955 := hc.trans (hh.trans aux_exact_endpoints.2.1.symm)
    have hn := auxPoint_injective k 1955 (by omega) (by decide) heq
    omega
  · have hc := toGrid_inj_of_bounds (aux_bounds k (by omega)) (aux_bounds l hl') (Sum.inl.inj (he.symm.trans he'))
    have hn := auxPoint_injective k l (by omega) hl' hc
    have heq:k=991 := by omega
    rw [he,heq,aux_exact_endpoints.2.2]

#print axioms west_aux_not_west_star
#print axioms west_aux_not_east_star
#print axioms east_aux_not_west_star
#print axioms east_aux_not_east_star
#print axioms aux_support_intersection
end HananiTutteGenusThree.Grid
