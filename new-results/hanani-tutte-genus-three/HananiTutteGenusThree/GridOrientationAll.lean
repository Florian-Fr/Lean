import HananiTutteGenusThree.GridCompassConsistency

namespace HananiTutteGenusThree.Grid
open HananiTutteGenusThree.Ribbon

namespace GridRotation
variable {F : Type} [DecidableEq F] [Fintype F] (R : GridRotation F)

/-- All interior rotations of a 9-by-9 all-facial block are the standard
compass rotations, or are all simultaneously reversed. -/
theorem all_compass_consistent (b : Block) (hgood:∀ u, blockCell b u∈R.goodCells) :
    ∃ orient : Bool, ∀ (i j : Fin 8) (C : Compass (interiorCoord b i j)),
      if orient then C.Pos R.ribbon.next else C.Neg R.ribbon.next := by
  classical
  let C0 := R.compass b hgood 0 0
  have heq (i j : Fin 8) (C : Compass (interiorCoord b i j)) :
      C.Pos R.ribbon.next ↔ C0.Pos R.ribbon.next := by
    have h : ∀ k : Nat, ∀ (i j : Fin 8), i.val+j.val=k →
        ∀ C : Compass (interiorCoord b i j), C.Pos R.ribbon.next ↔ C0.Pos R.ribbon.next := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro i j hk C
        by_cases hi : i.val=0
        · by_cases hj : j.val=0
          · have hi' : i=0 := Fin.ext hi
            have hj' : j=0 := Fin.ext hj
            subst i; subst j
            obtain ⟨he,hn,hw,hs⟩ := C.agree C0
            simp only [Compass.Pos,he,hn,hw,hs]
          · let j' : Fin 8 := ⟨j.val-1,by omega⟩
            let C' := R.compass b hgood i j'
            have hh : j'.val+1=j.val := by dsimp [j']; omega
            exact (R.vertical_compass_consistent b hgood i j' j hh C' C).symm.trans
              (ih (i.val+j'.val) (by omega) i j' rfl C')
        · let i' : Fin 8 := ⟨i.val-1,by omega⟩
          let C' := R.compass b hgood i' j
          have hh : i'.val+1=i.val := by dsimp [i']; omega
          exact (R.horizontal_compass_consistent b hgood i' i j hh C' C).symm.trans
            (ih (i'.val+j.val) (by omega) i' j rfl C')
    exact h _ i j rfl C
  by_cases hpos : C0.Pos R.ribbon.next
  · exact ⟨true,fun i j C => by simp only [ite_true]; exact (heq i j C).2 hpos⟩
  · refine ⟨false,fun i j C => ?_⟩
    simp only [Bool.false_eq_true,ite_false]
    rcases R.compass_order b hgood i j C with hp|hn
    · exact False.elim (hpos ((heq i j C).1 hp))
    · exact hn

#print axioms all_compass_consistent
end GridRotation
end HananiTutteGenusThree.Grid
