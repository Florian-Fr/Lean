import RandomThresholds.PlanarEnumerationDiskRelabel
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

/-- Concatenate the two actual polygon arc charts. Root is P(0)→Q(1),
and the shared third vertex is both P(1) and Q(0). -/
def parentOrder {l r : ℕ} (P : Fin (l+3)→V) (Q : Fin (r+3)→V) :
    Fin (l+r+2+3) → V := fun i =>
  if hi : i.val=0 then P 0
  else if hj : i.val < r+3 then Q ⟨i.val,hj⟩
  else P ⟨i.val-(r+3)+1,by have := i.isLt; omega⟩

omit [Finite V] [LinearOrder V] in theorem parentOrder_zero {l r : ℕ}
    (P : Fin (l+3)→V) (Q : Fin (r+3)→V) :
    parentOrder P Q 0=P 0 := by simp [parentOrder]

omit [Finite V] [LinearOrder V] in theorem parentOrder_one {l r : ℕ}
    (P : Fin (l+3)→V) (Q : Fin (r+3)→V) :
    parentOrder P Q 1=Q 1 := by simp [parentOrder]

omit [Finite V] [LinearOrder V] in theorem parentOrder_third {l r : ℕ}
    (P : Fin (l+3)→V) (Q : Fin (r+3)→V) :
    parentOrder P Q (cycleIndex (l+r+2) (r+3))=P 1 := by
  have hlt : r+3<l+r+2+3 := by omega
  have hv := cycleIndex_val_lt hlt
  simp [parentOrder,hv]

omit [Finite V] [LinearOrder V] in theorem parentOrder_arc_left {l r : ℕ}
    (P : Fin (l+3)→V) (Q : Fin (r+3)→V) :
    arcOrder (p:=l) (parentOrder P Q) (r+3) (l+r+2+3) = P := by
  funext i
  unfold arcOrder
  by_cases hi : i=0
  · rw [ite_eq_left hi,cycleIndex_wrap,parentOrder_zero,hi]
  · rw [ite_eq_right hi]
    have hip : 0 < i.val := by
      by_contra! h
      apply hi
      apply Fin.ext
      have : i.val=0 := by omega
      simpa using this
    have hilt := i.isLt
    have hv : (cycleIndex (l+r+2) (r+3+i.val-1)).val = r+3+i.val-1 :=
      cycleIndex_val_lt (by omega)
    have h0 : r+3+i.val-1 ≠ 0 := by omega
    have h1 : ¬ r+3+i.val-1 < r+3 := by omega
    simp only [parentOrder,hv,dite_eq_right h0,dite_eq_right h1]
    congr 1
    apply Fin.ext
    dsimp
    omega

omit [Finite V] [LinearOrder V] in theorem parentOrder_arc_right {l r : ℕ}
    (P : Fin (l+3)→V) (Q : Fin (r+3)→V) (hz : P 1=Q 0) :
    arcOrder (p:=r) (parentOrder P Q) 1 (r+3) = Q := by
  funext i
  unfold arcOrder
  by_cases hi : i=0
  · rw [ite_eq_left hi,parentOrder_third,hz,hi]
  · rw [ite_eq_right hi]
    have hip : 0 < i.val := by
      by_contra! h
      apply hi
      apply Fin.ext
      have : i.val=0 := by omega
      simpa using this
    have hilt := i.isLt
    have hv : (cycleIndex (l+r+2) (1+i.val-1)).val = i.val := by
      rw [cycleIndex_val_lt (by omega)]
      omega
    have h0 : i.val ≠ 0 := by omega
    simp only [parentOrder,hv,dite_eq_right h0,dite_eq_left hilt]

omit [Finite V] [LinearOrder V] in theorem parentOrder_injective {l r : ℕ}
    {P : Fin (l+3)→V} {Q : Fin (r+3)→V}
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hz : P 1=Q 0)
    (hI : ∀ i j, P i=Q j → P i=P 1) :
    Function.Injective (parentOrder P Q) := by
  intro i j he
  have hilt := i.isLt
  have hjlt := j.isLt
  by_cases hi : i.val=0
  · by_cases hj : j.val=0
    · exact Fin.ext (hi.trans hj.symm)
    · by_cases hjq : j.val < r+3
      · simp [parentOrder,hi,hj,hjq] at he
        have hh := hI 0 _ he
        exact False.elim (TopComb.TriangulatedSurfaces.fin_ne_add_one (0 : Fin (l+3)) (hP hh))
      · simp [parentOrder,hi,hj,hjq] at he
        have hh := hP he
        have hv := congrArg (fun a : Fin (l+3) => a.val) hh
        change 0=j.val-(r+3)+1 at hv
        omega
  · by_cases hj : j.val=0
    · by_cases hiq : i.val < r+3
      · simp [parentOrder,hi,hj,hiq] at he
        have hh := hI 0 _ he.symm
        exact False.elim (TopComb.TriangulatedSurfaces.fin_ne_add_one (0 : Fin (l+3)) (hP hh))
      · simp [parentOrder,hi,hj,hiq] at he
        have hh := hP he
        have hv := congrArg (fun a : Fin (l+3) => a.val) hh
        change i.val-(r+3)+1=0 at hv
        omega
    · by_cases hiq : i.val < r+3
      · by_cases hjq : j.val < r+3
        · simp [parentOrder,hi,hj,hiq,hjq] at he
          have hh := hQ he
          exact Fin.ext (congrArg (fun a : Fin (r+3) => a.val) hh)
        · simp [parentOrder,hi,hj,hiq,hjq] at he
          have hh := hI _ _ he.symm
          have hqz : Q ⟨i.val,hiq⟩ = Q 0 := he.trans (hh.trans hz)
          have hq' := congrArg (fun a : Fin (r+3) => a.val) (hQ hqz)
          change i.val=0 at hq'
          omega
      · by_cases hjq : j.val < r+3
        · simp [parentOrder,hi,hj,hiq,hjq] at he
          have hh := hI _ _ he
          have hqz : Q ⟨j.val,hjq⟩ = Q 0 := he.symm.trans (hh.trans hz)
          have hq' := congrArg (fun a : Fin (r+3) => a.val) (hQ hqz)
          change j.val=0 at hq'
          omega
        · simp [parentOrder,hi,hj,hiq,hjq] at he
          have hh := hP he
          have hv := congrArg (fun a : Fin (l+3) => a.val) hh
          change i.val-(r+3)+1=j.val-(r+3)+1 at hv
          apply Fin.ext
          omega

#print axioms parentOrder_injective
#print axioms parentOrder_arc_left
#print axioms parentOrder_arc_right
end RandomThresholds.PlanarEnumeration
