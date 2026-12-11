module

public import TopologicalFLM.BitMatrixElimination
public import TopologicalFLM.SheetElimination

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.BinaryMatrix
open TopComb

open Function BinaryElimination

def digit (z : F) := decide (z = 1)
def encodeRow {d : ℕ} (r : BinaryElimination.Row d) : Row :=
  (List.ofFn (fun i => digit (r.1.get i)),digit r.2)

theorem addBits_ofFn {d : ℕ} (f g : Fin d → Bool) :
    addBits (List.ofFn f) (List.ofFn g) = List.ofFn (fun i => xor (f i) (g i)) := by
  apply List.ext_getElem (by simp [addBits])
  intro i hi _
  have h : i < d := by simpa [addBits] using hi
  simp [addBits,atBit,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn,h]

theorem lead_encoded {d : ℕ} (r : BinaryElimination.Row (d+1)) :
    leading (encodeRow r) = digit (r.1.get 0) := by
  simp [leading,encodeRow,List.ofFn_succ]

private theorem drop_encoded {d : ℕ} (r : BinaryElimination.Row (d+1)) :
    (encodeRow r).1.tail = List.ofFn (fun i : Fin d => digit (r.1.get i.succ)) := by
  simp [encodeRow,List.ofFn_succ]

theorem vector_entry {d : ℕ} (f : Fin d → F) (i : Fin d) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get];rfl

theorem encode_strip {d : ℕ} (r : BinaryElimination.Row (d+1)) :
    ( (encodeRow r).1.tail, (encodeRow r).2 ) = encodeRow (strip r) := by
  rw [drop_encoded];simp [strip,encodeRow,vector_entry]

theorem encode_clear {d : ℕ} (r p : BinaryElimination.Row (d+1)) :
    reduce (encodeRow p) (encodeRow r) = encodeRow (clear p r) := by
  have hx : ∀ a b : F, xor (digit a) (digit b) = digit (a-b) := by decide
  unfold reduce
  rw [lead_encoded]
  rcases zero_or_one (r.1.get 0) with h|h
  · simp [digit,h,clear,encodeRow,vector_entry,List.ofFn_succ]
  rw [ite_eq_left (by simp [digit,h])]
  rw [drop_encoded,drop_encoded,addBits_ofFn]
  simp [clear,encodeRow,h,vector_entry,hx]

theorem pivot_encode {d : ℕ} (rs : List (BinaryElimination.Row (d+1))) :
    pivot (rs.map encodeRow) = ((rs.find? (fun r => digit (r.1.get 0))).map encodeRow).getD ([],false) := by
  unfold pivot
  simp [lead_encoded]
  cases rs.find? (fun r => digit (r.1.get 0)) <;> rfl

theorem solve_eq_run (d : ℕ) (rs : List (BinaryElimination.Row d)) :
    solve d (rs.map encodeRow) = (BinaryElimination.run d rs).1 := by
  induction d with
  | zero =>
    simp only [solve,iterate_zero,Function.id_def,BinaryElimination.run]
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, List.forall_mem_map, List.all_eq_true,decide_eq_true_eq]
    apply forall_congr';intro r;apply forall_congr';intro _
    rcases zero_or_one r.2 with h|h <;> simp [encodeRow,digit,h]
  | succ d ih =>
    change (((step^[d+1]) _).filter Prod.snd).isEmpty = _
    rw [iterate_succ_apply]
    change solve d (step (rs.map encodeRow)) = _
    simp only [BinaryElimination.run,step,pivot_encode,List.map_map]
    cases h : rs.find? (fun r => digit (r.1.get 0)) with
    | some p =>
      have he : rs.find? (fun r => decide (r.1.get 0 = 1)) = some p := h
      simp only [he,Option.map_some,Option.getD_some]
      exact (congrArg (solve d) (by simp [Function.comp_def,encode_clear])).trans (ih _)
    | none =>
      have he : rs.find? (fun r => decide (r.1.get 0 = 1)) = none := h
      simp only [he,Option.map_none,Option.getD_none]
      apply Eq.trans _ (ih _)
      apply congrArg (solve d)
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      have z := List.find?_eq_none.mp h r hr
      simp [reduce,lead_encoded,z,encode_strip]

/-- Solvability of an arbitrary rectangular binary system, for the same algorithm with a polynomial tape program. -/
theorem solve_correct (d : ℕ) (rs : List (BinaryElimination.Row d)) :
    solve d (rs.map encodeRow) = true ↔ ∃ x, Solves x rs := by
  rw [solve_eq_run,run_correct]

end TopologicalFLM.Algorithms.TapeMachine.BinaryMatrix
