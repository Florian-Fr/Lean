module

public import TopologicalFLM.TapeRing

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

variable {A B C : Type} [Wire A] [Wire B] [Wire C]
def Faithful (A : Type) [Wire A] := Function.Injective (enc (A := A))
theorem label_faithful : Faithful Label := by rintro ⟨x⟩ ⟨y⟩ h;exact congrArg Label.mk h
theorem nat_faithful : Faithful ℕ := fun x y h => by
  have he : size x = size y := congrArg List.length h
  simpa using he
theorem Faithful.pair (h : Faithful A) (j : Faithful B) : Faithful (A × B) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  have he := congrArg split eq;simp at he
  exact Prod.ext (h he.1) (j he.2)
theorem Faithful.list (h : Faithful A) : Faithful (List A) := by
  intro xs ys eq
  have he : size xs = size ys := congrArg List.length eq
  induction xs generalizing ys with
  | nil => exact ((size_zero_list ys).mp he.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      have hh := congrArg split eq
      simp at hh
      exact congrArg₂ List.cons (h hh.1) (ih hh.2 (congrArg List.length hh.2))
theorem Faithful.board (h : Faithful C) : Faithful (Board C) := by
  rintro ⟨d,g⟩ ⟨e,f⟩ he
  have hv : view ⟨d,g⟩ = view ⟨e,f⟩ := (nat_faithful.pair h.list.list.list) he
  have hd : d=e := congrArg Prod.fst hv
  cases hd
  have hf (i j) : get g i j = get f i j := by
    change fetch ⟨d,g⟩ _ _ = fetch ⟨d,f⟩ _ _
    rw [←items,←items,hv]
  congr 1
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simpa [get,show i ≤ d by omega,show j ≤ d by omega,Vector.get,Fin.cast] using hf i j
theorem input_faithful (h : Faithful A) : Faithful (Input A) := h.pair label_faithful.list.list
theorem output_faithful (t : LinearKit A) : Faithful (Output A) := by
  have h : Faithful A := t.scalar
  exact (label_faithful.pair h.list.board).pair (h.list.list.list.list.list.pair nat_faithful)
end TopologicalFLM.Algorithms.TapeMachine
