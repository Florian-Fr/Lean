module

public import TopologicalFLM.FieldCoordinates
public import TopologicalFLM.FieldKernelCost

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
open TapeMachine.Bound
variable {E A B : Type} [Wire E] [Wire A] [Wire B]

private def carry (f : E → B → A → B) (t : E × B) (a : A) := (t.1,f t.1 t.2 a)
omit [Wire E] [Wire A] [Wire B] in
private theorem carry_fold (f : E → B → A → B) (e : E) (s : List A) (b : B) :
    s.foldl (carry f) (e,b) = (e,s.foldl (f e) b) := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih => exact ih _

theorem fold_env (a : A) {f : E → B → A → B} (hf : Poly (fun t : (E × B) × A => f t.1.1 t.1.2 t.2))
    {s : E → List A} {b : E → B} (hs : Poly s) (hb : Poly b) (u : Bound)
    (hu : ∀ e i, i ≤ (s e).length → size (((s e).take i).foldl (f e) (b e)) ≤ u (size e)) :
    Poly (fun e => (s e).foldl (f e) (b e)) := by
  have h := fold_poly a (f := carry f) (left.fst.pair hf) hs (ident.pair hb) (2*var+1+u) (by
    intro e i hi;rw [carry_fold,size_pair];have := hu e i hi;simp;omega)
  exact h.snd.congr (by intro e;rw [carry_fold])

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [Wire F]
variable {d : E → ℕ} {s : E → Columns F} {z : E → List F}
omit [DecidableEq F] in
theorem augmented_poly (faith : Faithful F) (hd : Poly d) (hs : Poly s) (hz : Poly z) :
    Poly (fun e => augmented (d e) (s e) (z e)) := by
  have neg := finite_lookup faith (fun a : F => -a) 0
  exact poly_enum hd ((neg.comp ((entry_poly 0).comp ((hz.comp left).pair right))).cons
    ((hs.comp left).map ((entry_poly 0).comp (right.pair left.snd))))

theorem witness_poly (faith : Faithful F) (hd : Poly d) (hs : Poly s) (hz : Poly z) :
    Poly (fun e => witness (d e) (s e) (z e)) := by
  have gs := (kernel_poly faith).comp (((BinaryMatrix.length_poly.comp hs).inc).pair (augmented_poly faith hd hs hz))
  exact (head_poly []).comp (gs.filter ((finite_lookup faith (fun a : F => decide (a≠0)) false).comp
    ((head_poly 0).comp right)))

theorem member_poly (faith : Faithful F) (hd : Poly d) (hs : Poly s) (hz : Poly z) :
    Poly (fun e => member (d e) (s e) (z e)) :=
  (finite_lookup faith (fun a : F => decide (a≠0)) false).comp ((head_poly 0).comp (witness_poly faith hd hs hz))

theorem coords_poly (faith : Faithful F) (hd : Poly d) (hs : Poly s) (hz : Poly z) :
    Poly (fun e => coords (d e) (s e) (z e)) := by
  have wp := witness_poly faith hd hs hz
  exact poly_enum (BinaryMatrix.length_poly.comp hs) ((finite_lookup (faith.pair faith)
    (fun t : F × F => t.1/t.2) 0).comp (((entry_poly 0).comp ((wp.comp left).pair right.inc)).pair
      ((head_poly 0).comp (wp.comp left))))

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
