import HananiTutteGenusThree.AuxDisjoint

set_option linter.deprecated false

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

theorem left_idx_injective :
    ∀ s t : Fin 12, s.val%4<2 → t.val%4<2 → leftPortIdx s=leftPortIdx t → s=t := by decide
theorem right_idx_injective :
    ∀ s t : Fin 12, 2≤s.val%4 → 2≤t.val%4 → rightPortIdx s=rightPortIdx t → s=t := by decide
theorem left_idx_not_reserved :
    ∀ s : Fin 12, s.val%4<2 → leftPortIdx s≠0 := by decide
theorem right_idx_not_reserved :
    ∀ s : Fin 12, 2≤s.val%4 → rightPortIdx s≠6 := by decide

def StarSupport (b : Block) (s : Fin 12) (v : KVertex) : Prop :=
  if s.val%4<2 then WestLegSupport b (leftPortIdx s) s v else EastLegSupport b (rightPortIdx s) s v


theorem star_support_intersection (b : Block) (s t : Fin 12) (hne:s≠t)
    (v : KVertex) (h:StarSupport b s v) (h':StarSupport b t v) :
    v=.inr (centerOf s) ∧ v=.inr (centerOf t) := by
  unfold StarSupport at h h'
  split_ifs at h h' with hs ht
  · exact west_support_intersection b _ _ s t (fun he=>hne (left_idx_injective s t hs ht he)) v h h'
  · exact west_east_support_intersection b _ _ s t v h h'
  · exact (west_east_support_intersection b _ _ t s v h' h).symm
  · exact east_support_intersection b _ _ s t (fun he=>hne (right_idx_injective s t (by omega) (by omega) he)) v h h'

theorem aux_star_support_disjoint (b : Block) (s : Fin 12) (v : KVertex) :
    (WestAuxSupport b v ∨ EastAuxSupport b v) → StarSupport b s v → False := by
  intro ha hs
  unfold StarSupport at hs
  by_cases h:s.val%4<2
  · rw [if_pos h] at hs
    rcases ha with ha|ha
    · exact west_aux_not_west_star b v _ (left_idx_not_reserved s h) s ha hs
    · exact east_aux_not_west_star b v _ (left_idx_not_reserved s h) s ha hs
  · rw [if_neg h] at hs
    rcases ha with ha|ha
    · exact west_aux_not_east_star b v _ (right_idx_not_reserved s (by omega)) s ha hs
    · exact east_aux_not_east_star b v _ (right_idx_not_reserved s (by omega)) s ha hs

theorem aux_paths_intersection (b : Block)
    (i : Fin ((leftAuxToSpine b).length+1)) (j : Fin ((rightAuxToSpine b).length+1))
    (he:(leftAuxToSpine b).point i=(rightAuxToSpine b).point j) : i=0 ∧ j=0 := by
  let P := leftAuxToSpine b
  let Q := rightAuxToSpine b
  have hi := aux_support_intersection b _ (leftAuxToSpine_support b i) (he.symm ▸ rightAuxToSpine_support b j)
  exact ⟨P.inj (hi.trans P.start.symm),Q.inj (he.symm.trans (hi.trans Q.start.symm))⟩

#print axioms star_support_intersection
#print axioms aux_star_support_disjoint
#print axioms aux_paths_intersection
end HananiTutteGenusThree.Grid
