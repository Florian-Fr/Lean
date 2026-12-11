module

public import TopologicalFLM.FieldCoordinateCost
public import TopologicalFLM.OrderedFaceDifferential

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
open TapeMachine.Bound Function
variable {A E : Type} [Wire A] [Wire E]
theorem drop_poly : Poly (fun x : List A × ℕ => x.1.drop x.2) := by
  have h := iter (B := List A × ℕ) tails left right var (by
    rintro ⟨s,n⟩ i _;rw [tail_iter];exact (drop_size _ _).trans (by simp;omega))
  exact h.congr (by simp [tail_iter])

theorem take_poly (a : A) : Poly (fun t : List A × ℕ => t.1.take t.2) := by
  have h := poly_enum (f := fun t : List A × ℕ => entry a t.1) (FaceWords.min_poly.comp (right.pair (BinaryMatrix.length_poly.comp left)))
    ((entry_poly a).comp (left.fst.pair right))
  apply h.congr
  rintro ⟨s,n⟩
  apply List.ext_getElem (by simp)
  intro i hi _
  have hx : i < s.length := by simp at hi;omega
  simp [enum,entry,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hx]
theorem erase_poly (a : A) : Poly (fun t : List A × ℕ => t.1.eraseIdx t.2) :=
  (append.comp ((take_poly a).pair (drop_poly.comp (left.pair right.inc)))).congr
    (fun t => (List.eraseIdx_eq_take_drop_succ t.1 t.2).symm)

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix

namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {A F E : Type} [Wire E] [Wire A] [Field F] [Fintype F] [Wire F]
omit [Fintype F] in
theorem sign_poly : Poly (fun n : ℕ => (-1:F)^n) := by
  apply (BinaryMatrix.odd_poly.cond (fixed (-1:F)) (fixed 1)).congr
  intro n
  rw [neg_one_pow_eq_ite]
  simp only [BinaryMatrix.oddBit,decide_eq_true_eq,Nat.even_iff]
  split_ifs <;> first | rfl | omega

theorem delta_poly (a : A) (faith : Faithful F) {w : E → List A} {f : E → List A → F}
    (hw : Poly w) (hf : Poly (fun t : E × List A => f t.1 t.2)) :
    Poly (fun e => delta (f e) (w e)) := by
  have mul := finite_lookup (faith.pair faith) (fun t : F × F => t.1*t.2) 0
  have l := poly_enum (f := fun e i => (-1:F)^i * f e ((w e).eraseIdx i)) (BinaryMatrix.length_poly.comp hw) (mul.comp
    ((sign_poly.comp right).pair (hf.comp (left.pair ((erase_poly a).comp ((hw.comp left).pair right))))))
  exact ((sum_poly faith).comp l).congr (by intro e;rw [enum_eq_ofFn,List.sum_ofFn];rfl)

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
