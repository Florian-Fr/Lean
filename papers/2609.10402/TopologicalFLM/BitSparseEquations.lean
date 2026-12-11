module

public import TopologicalFLM.BitMatrixCorrect
import all TopologicalFLM.SheetElimination

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.BinaryMatrix
open TopComb

open Function TapeMachine.Bound BinaryElimination
variable {A : Type} [DecidableEq A]

def advance (a₀ : A) (x : A × List A × ℕ) :=
  if x.2.1 = [] ∨ x.2.1.headD a₀ = x.1 then x else (x.1, x.2.1.tail, x.2.2+1)

private theorem advance_count (a₀ a : A) (n : ℕ) (xs : List A) (i : ℕ) (h : xs.length ≤ n) :
    ((advance a₀)^[n] (a,xs,i)).2.2 = i + xs.idxOf a := by
  induction n generalizing xs i with
  | zero => obtain rfl := List.length_eq_zero_iff.mp (show xs.length = 0 by omega);simp
  | succ n ih =>
    cases xs with
    | nil => simp [iterate_fixed (f := advance a₀) (x := (a,[],i)) (by simp [advance])]
    | cons b bs =>
      by_cases hb : b = a
      · subst b
        rw [iterate_fixed (f := advance a₀) (x := (a,a::bs,i)) (by simp [advance])]
        simp
      rw [iterate_succ_apply]
      simp [advance,hb,ih bs (i+1) (by simpa using h),Nat.add_comm,Nat.add_left_comm]

theorem index_poly [Wire A] (faith : Faithful A) (a₀ : A) (empty : enc a₀ = []) :
    Poly (fun x : List A × A => x.1.idxOf x.2) := by
  have hs : Poly (advance a₀) := by
    have j : Poly (fun x : A × List A × ℕ => x.2.1.headD a₀) := (front a₀ empty).comp right.fst
    apply (right.fst.chooseList ident ((j.equal left faith).cond ident
      (left.pair ((tails.comp right.fst).pair right.snd.inc)))).congr
    rintro ⟨a,s,k⟩;by_cases h : s = [] <;> simp [advance,h]
  have hi : Poly (fun x : List A × A => (x.2,x.1,0)) := right.pair (left.pair (fixed 0))
  obtain ⟨p,hp⟩ := bounded hi
  have hm (x : A × List A × ℕ) : size (advance a₀ x) ≤ size x := by
    rcases x with ⟨a,s,k⟩
    cases s with
    | nil => simp [advance]
    | cons b bs => simp [advance];split <;> simp; omega
  have ht (i) (x : A × List A × ℕ) : size ((advance a₀)^[i] x) ≤ size x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply'];exact (hm _).trans ih
  have h := iter hs hi (length_poly.comp left) p (fun x i _ => (ht i _).trans (hp x))
  exact h.snd.snd.congr (by rintro ⟨s,a⟩;simp [advance_count a₀ a _ s 0 le_rfl])

def oddBit (n : ℕ) := decide (n%2 = 1)
theorem odd_poly : Poly oddBit :=
  ((halve.plus halve).inc.chooseEQ ident (fixed true) (fixed false)).congr
    (by intro n;unfold oddBit;split_ifs <;> simp_all <;> omega)

def columnList (es : List (Equation A)) := es.flatMap Prod.fst
def coefficient (cs : List A) (xs : List A) (i : ℕ) :=
  oddBit ((xs.filter (fun a => decide (cs.idxOf a = i))).length)
def denseRow (cs : List A) (e : Equation A) : Row :=
  ((List.range (cs.length+1)).map (coefficient cs e.1), e.2)
def consistent (es : List (Equation A)) :=
  let cs := columnList es
  solve (cs.length+1) (es.map (denseRow cs))

theorem consistent_poly [Wire A] (faith : Faithful A) (a₀ : A) (empty : enc a₀ = []) :
    Poly (consistent (A := A)) := by
  have v : Poly (columnList (A := A)) := ident.flat right.fst
  have coef : Poly (fun x : (List A × List A) × ℕ => coefficient x.1.1 x.1.2 x.2) := by
    have ix : Poly (fun x : ((List A × List A) × ℕ) × A => x.1.1.1.idxOf x.2) := (index_poly faith a₀ empty).comp (left.fst.fst.pair right)
    have eqp : Poly (fun x : ((List A × List A) × ℕ) × A => decide (x.1.1.1.idxOf x.2 = x.1.2)) :=
      ix.equal left.snd nat_faithful
    exact odd_poly.comp (length_poly.comp (left.snd.filter eqp))
  have row : Poly (fun x : List A × Equation A => denseRow x.1 x.2) :=
    ((length_poly.comp left).inc.ranges.map (coef.comp ((left.fst.pair left.snd.fst).pair right))).pair right.snd
  exact solve_poly.comp ((length_poly.comp v).inc.pair (ident.map (row.comp ((v.comp left).pair right))))

theorem coefficient_eq (cs xs : List A) (i : Fin (cs.length+1)) :
    coefficient cs xs i = digit (BinaryElimination.weight (column cs) i xs) := by
  have flip : ∀ z : F, digit (1+z) = !(digit z) := by decide
  have odd_succ (n : ℕ) : oddBit (n+1) = !(oddBit n) := by
    unfold oddBit;apply Bool.eq_iff_iff.mpr;simp;omega
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : cs.idxOf a = i.val
    · have j : column cs a = i := Fin.ext h
      simpa [coefficient,h,BinaryElimination.weight,j,odd_succ,flip] using congrArg Bool.not ih
    have j : column cs a ≠ i := fun e => h (congrArg Fin.val e)
    simpa [coefficient,h,BinaryElimination.weight,j] using ih

theorem denseRow_eq (cs : List A) (e : Equation A) : denseRow cs e = encodeRow (rowOf (column cs) e) := by
  apply Prod.ext
  · apply List.ext_getElem (by simp [denseRow,encodeRow])
    intro i hi _
    have h : i < cs.length+1 := by simpa [denseRow] using hi
    simp only [denseRow,List.getElem_map,List.getElem_range,encodeRow,List.getElem_ofFn]
    simpa only [rowOf,vector_entry] using coefficient_eq cs e.1 ⟨i,h⟩
  change e.2 = digit (bit e.2)
  cases e.2 <;> decide

/-- Correctness and polynomial bit cost apply to the sparse input, including the search for columns
and parity of repeated occurrences. -/
theorem consistent_correct (es : List (Equation A)) :
    consistent es = true ↔ ∃ f : A → Bool, ∀ e ∈ es, (e.1.map f).foldl xor false = e.2 := by
  let cs := columnList es
  change solve _ (es.map (denseRow cs)) = true ↔ _
  rw [show es.map (denseRow cs) = (es.map (rowOf (column cs))).map encodeRow by
    simp [List.map_map,Function.comp_def,denseRow_eq]]
  rw [solve_correct]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun a => digit (x (column cs a)), fun e he => bit_inj ?_⟩
    have h := hx (rowOf (column cs) e) (List.mem_map_of_mem he)
    rw [eval_row] at h
    rw [bit_fold]
    change _ = bit e.2 at h
    simpa only [digit,show bit false = 0 from rfl,zero_add,List.map_map,Function.comp_def,bit_read] using h
  rintro ⟨f,hf⟩
  let x (i : Fin (cs.length+1)) := (cs[i.val]?).elim 0 (fun a => bit (f a))
  refine ⟨x,fun r hr => ?_⟩
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  have hm : e.1.map (fun a => x (column cs a)) = e.1.map (fun a => bit (f a)) := by
    apply List.map_congr_left
    intro a ha
    have hc : a ∈ cs := List.mem_flatMap.mpr ⟨e,he,ha⟩
    simp [x,column,List.getElem?_idxOf hc]
  rw [eval_row,hm]
  have h := congrArg bit (hf e he)
  rw [bit_fold] at h
  change _ = bit e.2
  simpa only [show bit false = 0 from rfl,zero_add,List.map_map,Function.comp_def] using h

end TopologicalFLM.Algorithms.TapeMachine.BinaryMatrix
