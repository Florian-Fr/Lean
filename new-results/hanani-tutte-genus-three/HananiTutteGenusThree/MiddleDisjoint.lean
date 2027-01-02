import HananiTutteGenusThree.BlockDisjoint

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

theorem west_mid_point (b : Block) (i : Fin ((westMidPath b).length+1)) :
    (westMidPath b).point i=.inl (toGrid (combMiddle b (3-i.val))) := by rfl

theorem east_mid_point (b : Block) (i : Fin ((eastMidPath b).length+1)) :
    (eastMidPath b).point i=.inl (toGrid (combMiddle b (3+i.val))) := by rfl

theorem middle_strict (b : Block) (i : Nat) (hi:i≤7) :
    StrictBlock b (combMiddle b i) := by simp [StrictBlock,combMiddle]; omega

theorem middle_paths_intersection (b : Block)
    (i : Fin ((westMidPath b).length+1)) (j : Fin ((eastMidPath b).length+1))
    (he:(westMidPath b).point i=(eastMidPath b).point j) : i=0 ∧ j=0 := by
  have hi:i.val≤3 := by have h:=i.isLt; change i.val<4 at h; omega
  have hj:j.val≤4 := by have h:=j.isLt; change j.val<5 at h; omega
  rw [west_mid_point,east_mid_point] at he
  have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b _ (by omega)))
    (strict_bounds b _ (middle_strict b _ (by omega))) (Sum.inl.inj he)
  have hc := congrArg Prod.fst hh
  simp [combMiddle] at hc
  exact ⟨Fin.ext (show i.val=0 from by omega),Fin.ext (show j.val=0 from by omega)⟩

theorem west_mid_only_west_spine_finish (b : Block)
    (i : Fin ((westMidPath b).length+1)) (j : Fin 7)
    (he:(westMidPath b).point i=.inl (toGrid (westSpine b j.val))) :
    i.val=(westMidPath b).length ∧ j.val=3 := by
  have hi:i.val≤3 := by have h:=i.isLt; change i.val<4 at h; omega
  rw [west_mid_point] at he
  have hb := block_bounds b
  have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b _ (by omega)))
    (by simp [westSpine]; omega) (Sum.inl.inj he)
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp [combMiddle,westSpine] at hx hy
  change i.val=3 ∧ j.val=3
  omega

theorem east_mid_only_east_spine_finish (b : Block)
    (i : Fin ((eastMidPath b).length+1)) (j : Fin 7)
    (he:(eastMidPath b).point i=.inl (toGrid (eastSpine b j.val))) :
    i.val=(eastMidPath b).length ∧ j.val=3 := by
  have hi:i.val≤4 := by have h:=i.isLt; change i.val<5 at h; omega
  rw [east_mid_point] at he
  have hb := block_bounds b
  have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b _ (by omega)))
    (by simp [eastSpine]; omega) (Sum.inl.inj he)
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  simp [combMiddle,eastSpine] at hx hy
  change i.val=4 ∧ j.val=3
  omega

theorem west_mid_avoids_east_spine (b : Block)
    (i : Fin ((westMidPath b).length+1)) (j : Fin 7) :
    (westMidPath b).point i≠.inl (toGrid (eastSpine b j.val)) := by
  intro he
  have hi:i.val≤3 := by have h:=i.isLt; change i.val<4 at h; omega
  rw [west_mid_point] at he
  have hb := block_bounds b
  have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b _ (by omega)))
    (by simp [eastSpine]; omega) (Sum.inl.inj he)
  have hx := congrArg Prod.fst hh
  simp [combMiddle,eastSpine] at hx
  omega

theorem east_mid_avoids_west_spine (b : Block)
    (i : Fin ((eastMidPath b).length+1)) (j : Fin 7) :
    (eastMidPath b).point i≠.inl (toGrid (westSpine b j.val)) := by
  intro he
  have hi:i.val≤4 := by have h:=i.isLt; change i.val<5 at h; omega
  rw [east_mid_point] at he
  have hb := block_bounds b
  have hh := toGrid_inj_of_bounds (strict_bounds b _ (middle_strict b _ (by omega)))
    (by simp [westSpine]; omega) (Sum.inl.inj he)
  have hx := congrArg Prod.fst hh
  simp [combMiddle,westSpine] at hx

#print axioms middle_paths_intersection
#print axioms west_mid_only_west_spine_finish
#print axioms east_mid_only_east_spine_finish
end HananiTutteGenusThree.Grid
