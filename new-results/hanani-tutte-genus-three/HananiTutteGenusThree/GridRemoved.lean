import HananiTutteGenusThree.GridGraph

namespace HananiTutteGenusThree.Grid

set_option maxHeartbeats 300000
set_option maxRecDepth 5000

/-- The sixteen removed rungs are two columns times eight rows. -/
def removedEquiv : {p : HAll // Removed p} ≃ Fin 2 × Fin 8 where
  toFun p := (if p.val.1.val=100 then 0 else 1, ⟨p.val.2.val-480,by have := p.prop.2.2; omega⟩)
  invFun p := ⟨(⟨if p.1=0 then 100 else 899,by split_ifs <;> omega⟩,⟨480+p.2.val,by omega⟩),
    by unfold Removed; split_ifs <;> simp <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rcases p.prop.1 with h|h
      · simp [h,Fin.ext_iff]
      · simp [h,Fin.ext_iff]
    · apply Fin.ext
      have h := p.prop.2.1
      simp
      omega
  right_inv p := by
    apply Prod.ext
    · rcases p with ⟨i,j⟩
      fin_cases i <;> rfl
    · apply Fin.ext
      simp


end HananiTutteGenusThree.Grid
