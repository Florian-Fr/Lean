import HananiTutteGenusThree.BlockDisjoint

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

/-- Actual west/east continued star paths in their respective branches. These
lemmas avoid dependent endpoint transports present in the artifact combPaths. -/
theorem west_star_paths_intersection (b : Block) (s t : Fin 12)
    (hs:s.val%4<2) (ht:t.val%4<2) (hne:s≠t)
    (i : Fin ((leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).length+1))
    (j : Fin ((leftStarPath b (leftPortIdx t) t (leftPort_exact t ht)).length+1))
    (he : (leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).point i =
          (leftStarPath b (leftPortIdx t) t (leftPort_exact t ht)).point j) : i=0 ∧ j=0 := by
  let P := leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)
  let Q := leftStarPath b (leftPortIdx t) t (leftPort_exact t ht)
  have h1 := leftStarPath_support b (leftPortIdx s) s (leftPort_exact s hs) i
  have h2 := leftStarPath_support b (leftPortIdx t) t (leftPort_exact t ht) j
  have h := west_support_intersection b _ _ s t (fun h=>hne (left_idx_injective s t hs ht h)) _
    h1 (he.symm ▸ h2)
  exact ⟨P.inj (h.1.trans P.start.symm),Q.inj (he.symm.trans (h.2.trans Q.start.symm))⟩

theorem east_star_paths_intersection (b : Block) (s t : Fin 12)
    (hs:2≤s.val%4) (ht:2≤t.val%4) (hne:s≠t)
    (i : Fin ((rightStarPath b (rightPortIdx s) s (rightPort_exact s hs)).length+1))
    (j : Fin ((rightStarPath b (rightPortIdx t) t (rightPort_exact t ht)).length+1))
    (he : (rightStarPath b (rightPortIdx s) s (rightPort_exact s hs)).point i =
          (rightStarPath b (rightPortIdx t) t (rightPort_exact t ht)).point j) : i=0 ∧ j=0 := by
  let P := rightStarPath b (rightPortIdx s) s (rightPort_exact s hs)
  let Q := rightStarPath b (rightPortIdx t) t (rightPort_exact t ht)
  have h1 := rightStarPath_support b (rightPortIdx s) s (rightPort_exact s hs) i
  have h2 := rightStarPath_support b (rightPortIdx t) t (rightPort_exact t ht) j
  have h := east_support_intersection b _ _ s t (fun h=>hne (right_idx_injective s t hs ht h)) _
    h1 (he.symm ▸ h2)
  exact ⟨P.inj (h.1.trans P.start.symm),Q.inj (he.symm.trans (h.2.trans Q.start.symm))⟩

theorem opposite_star_paths_intersection (b : Block) (s t : Fin 12)
    (hs:s.val%4<2) (ht:2≤t.val%4)
    (i : Fin ((leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).length+1))
    (j : Fin ((rightStarPath b (rightPortIdx t) t (rightPort_exact t ht)).length+1))
    (he : (leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).point i =
          (rightStarPath b (rightPortIdx t) t (rightPort_exact t ht)).point j) : i=0 ∧ j=0 := by
  let P := leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)
  let Q := rightStarPath b (rightPortIdx t) t (rightPort_exact t ht)
  have h1 := leftStarPath_support b (leftPortIdx s) s (leftPort_exact s hs) i
  have h2 := rightStarPath_support b (rightPortIdx t) t (rightPort_exact t ht) j
  have h := west_east_support_intersection b _ _ s t _ h1 (he.symm ▸ h2)
  exact ⟨P.inj (h.1.trans P.start.symm),Q.inj (he.symm.trans (h.2.trans Q.start.symm))⟩

theorem west_star_avoids_west_aux (b : Block) (s : Fin 12) (hs:s.val%4<2)
    (i : Fin ((leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).length+1))
    (j : Fin ((leftAuxToSpine b).length+1)) :
    (leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).point i≠(leftAuxToSpine b).point j := by
  intro he
  exact west_aux_not_west_star b _ _ (left_idx_not_reserved s hs) s (leftAuxToSpine_support b j)
    (he ▸ leftStarPath_support b (leftPortIdx s) s (leftPort_exact s hs) i)

theorem west_star_avoids_east_aux (b : Block) (s : Fin 12) (hs:s.val%4<2)
    (i : Fin ((leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).length+1))
    (j : Fin ((rightAuxToSpine b).length+1)) :
    (leftStarPath b (leftPortIdx s) s (leftPort_exact s hs)).point i≠(rightAuxToSpine b).point j := by
  intro he
  exact east_aux_not_west_star b _ _ (left_idx_not_reserved s hs) s (rightAuxToSpine_support b j)
    (he ▸ leftStarPath_support b (leftPortIdx s) s (leftPort_exact s hs) i)

theorem east_star_avoids_west_aux (b : Block) (s : Fin 12) (hs:2≤s.val%4)
    (i : Fin ((rightStarPath b (rightPortIdx s) s (rightPort_exact s hs)).length+1))
    (j : Fin ((leftAuxToSpine b).length+1)) :
    (rightStarPath b (rightPortIdx s) s (rightPort_exact s hs)).point i≠(leftAuxToSpine b).point j := by
  intro he
  exact west_aux_not_east_star b _ _ (right_idx_not_reserved s hs) s (leftAuxToSpine_support b j)
    (he ▸ rightStarPath_support b (rightPortIdx s) s (rightPort_exact s hs) i)

theorem east_star_avoids_east_aux (b : Block) (s : Fin 12) (hs:2≤s.val%4)
    (i : Fin ((rightStarPath b (rightPortIdx s) s (rightPort_exact s hs)).length+1))
    (j : Fin ((rightAuxToSpine b).length+1)) :
    (rightStarPath b (rightPortIdx s) s (rightPort_exact s hs)).point i≠(rightAuxToSpine b).point j := by
  intro he
  exact east_aux_not_east_star b _ _ (right_idx_not_reserved s hs) s (rightAuxToSpine_support b j)
    (he ▸ rightStarPath_support b (rightPortIdx s) s (rightPort_exact s hs) i)

#print axioms west_star_paths_intersection
#print axioms east_star_paths_intersection
#print axioms opposite_star_paths_intersection
#print axioms west_star_avoids_west_aux
#print axioms east_star_avoids_east_aux
end HananiTutteGenusThree.Grid
