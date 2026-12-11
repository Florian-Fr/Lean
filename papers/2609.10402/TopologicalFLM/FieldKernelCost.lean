module

public import TopologicalFLM.FieldKernel

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
open TapeMachine.Bound BinaryMatrix
variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [Wire F]
variable {E : Type} [Wire E]
variable {r p v : E → List F} {s : E → Columns F} {d : E → ℕ}

omit [DecidableEq F] in
theorem dot_poly (faith : Faithful F) (hv : Poly v) (hr : Poly r) :
    Poly (fun x => dot (v x) (r x)) := by
  have mul := finite_lookup (faith.pair faith) (fun t : F × F => t.1*t.2) 0
  exact (sum_poly faith).comp (poly_enum (BinaryMatrix.length_poly.comp hv) (mul.comp
    (((entry_poly 0).comp ((hv.comp left).pair right)).pair
      ((entry_poly 0).comp ((hr.comp left).pair right)))))

theorem dotPivot_poly (faith : Faithful F) (hr : Poly r) (hs : Poly s) :
    Poly (fun x => dotPivot (r x) (s x)) :=
  (head_poly []).comp (hs.filter ((finite_lookup faith (fun a : F => decide (a≠0)) false).comp
    (dot_poly faith right (hr.comp left))))

omit [DecidableEq F] in
theorem projectRow_poly (faith : Faithful F) (hr : Poly r) (hp : Poly p) (hv : Poly v) :
    Poly (fun x => projectRow (r x) (p x) (v x)) := by
  have div := finite_lookup (faith.pair faith) (fun t : F × F => t.1/t.2) 0
  have mul := finite_lookup (faith.pair faith) (fun t : F × F => t.1*t.2) 0
  have sub := finite_lookup (faith.pair faith) (fun t : F × F => t.1-t.2) 0
  have a := div.comp ((dot_poly faith hv hr).pair (dot_poly faith hp hr))
  exact poly_enum (BinaryMatrix.length_poly.comp hv) (sub.comp
    (((entry_poly 0).comp ((hv.comp left).pair right)).pair
      (mul.comp ((a.comp left).pair ((entry_poly 0).comp ((hp.comp left).pair right))))))

theorem kill_poly (faith : Faithful F) :
    Poly (fun t : Columns F × List F => kill t.1 t.2) :=
  left.map (projectRow_poly faith left.snd ((dotPivot_poly faith right left).comp left) right)

omit [DecidableEq F] [Fintype F] in
theorem units_poly : Poly (units F) :=
  poly_enum ident (poly_enum left (right.chooseEQ left.snd (fixed 1) (fixed 0)))

omit [Field F] [DecidableEq F] [Fintype F] in
theorem rect_bound (m : ℕ) (hm : ∀ a : F, size a ≤ m) (k : ℕ) (s : Columns F) (h : Rect k s) :
    size s ≤ s.length * (2*(k*(2*m+1))+1) := by
  apply list_bound
  intro v hv
  simpa [h v hv] using list_bound v (fun a _ => hm a)

/-- A polynomial bound on the executed bit instructions, for arbitrary rectangular inputs. -/
theorem kernel_poly (faith : Faithful F) : Poly (fun t : ℕ × Columns F => kernel t.1 t.2) := by
  obtain ⟨m,hm⟩ := size_cap (A := F)
  apply fold_poly [] (kill_poly faith) right (units_poly.comp left)
    (var*(2*(var*(2*const m+1))+1))
  rintro ⟨n,rows⟩ i _
  have ⟨hc,hr⟩ := kernel_shape (F := F) n (rows.take i)
  have h := rect_bound m hm n _ hr
  rw [hc] at h
  have hn : n ≤ size (n,rows) := by simp;omega
  change size (kernel n (rows.take i)) ≤ size (n,rows)*(2*(size (n,rows)*(2*m+1))+1)
  exact h.trans (by gcongr)

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
