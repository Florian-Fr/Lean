import HananiTutteGenusThree.GridActualPaths
import HananiTutteGenusThree.CombGeometry

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace HananiTutteGenusThree.Grid
set_option linter.unusedSectionVars false

namespace KPath
variable {v w : KVertex}

/-- Append a new vertex adjacent to the finish and outside an existing path. -/
def appendOne (P : KPath v w) (z : KVertex) (ha:Adj w z)
    (hn:∀ i, P.point i≠z) : KPath v z where
  length:=P.length+1
  point:=fun i=> if h:i.val≤P.length then P.point ⟨i.val,by omega⟩ else z
  inj:=by
    intro i j he
    dsimp only at he
    split_ifs at he with hi hj
    · apply Fin.ext
      have hh := congrArg (fun z : Fin (P.length+1)=>z.val) (P.inj he)
      exact hh
    · exact False.elim (hn _ he)
    · exact False.elim (hn _ he.symm)
    · exact Fin.ext (by omega)
  start:=by simp only [Fin.val_zero,zero_le,dif_pos]; exact P.start
  finish:=by simp
  step:=by
    intro i
    have hi:i.val≤P.length := by omega
    simp only [hi,dif_pos]
    by_cases h:i.val<P.length
    · have h' : i.val+1≤P.length := by omega
      simp only [h',dif_pos]
      exact P.step ⟨i.val,h⟩
    · have h' : ¬i.val+1≤P.length := by omega
      simp only [h',dif_neg]
      have he : (⟨i.val,by omega⟩ : Fin (P.length+1))=⟨P.length,by omega⟩ := Fin.ext (by change i.val=P.length; omega)
      rw [he,P.finish]
      exact ha

/-- Prepend a new vertex adjacent to the start and outside an existing path. -/
def prependOne (P : KPath v w) (z : KVertex) (ha:Adj z v)
    (hn:∀ i, P.point i≠z) : KPath z w where
  length:=P.length+1
  point:=fun i=> if h:i.val=0 then z else P.point ⟨i.val-1,by omega⟩
  inj:=by
    intro i j he
    dsimp only at he
    split_ifs at he with hi hj
    · exact Fin.ext (hi.trans hj.symm)
    · exact False.elim (hn _ he.symm)
    · exact False.elim (hn _ he)
    · have hh := congrArg Fin.val (P.inj he)
      change i.val-1=j.val-1 at hh
      exact Fin.ext (by omega)
  start:=by simp
  finish:=by
    dsimp only
    rw [dif_neg (by omega : P.length+1≠0)]
    simpa using P.finish
  step:=by
    intro i
    have h' : ¬i.val+1=0 := by omega
    simp only [h',dif_neg,Nat.add_sub_cancel]
    by_cases h:i.val=0
    · simpa [h,P.start] using ha
    · simp only [h,dif_neg]
      have ht:i.val-1<P.length := by omega
      have he : i.val-1+1=i.val := by omega
      simpa only [he,ite_false,dite_false] using P.step ⟨i.val-1,ht⟩

end KPath

end HananiTutteGenusThree.Grid
