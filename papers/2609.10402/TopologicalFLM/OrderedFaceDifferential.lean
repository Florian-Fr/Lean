module

public import TopologicalFLM.FieldCoordinates

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
open TopComb
open FieldMatrix
variable {A F : Type} [Field F]

/-- Signed simplicial coboundary in the order of the vertices of the face. -/
def delta (f : List A → F) (w : List A) :=
  ∑ i : Fin w.length, (-1:F)^i.val * f (w.eraseIdx i.val)
def cup (a : ℕ) (f g : List A → F) (w : List A) := f (w.take (a+1)) * g (w.drop a)

@[simp] theorem delta_nil (f : List A → F) : delta f [] = 0 := by simp [delta]
theorem delta_cons (x : A) (w : List A) (f : List A → F) :
    delta f (x::w) = f w - delta (fun u => f (x::u)) w := by
  change (∑ i : Fin (w.length+1), (-1:F)^i.val * f ((x::w).eraseIdx i.val)) = _
  rw [Fin.sum_univ_succ]
  simp [delta,pow_succ,sub_eq_add_neg]

theorem delta_sub (f g : List A → F) (w : List A) :
    delta (fun u => f u - g u) w = delta f w - delta g w := by simp [delta,mul_sub,Finset.sum_sub_distrib]

theorem delta_scale (c : F) (f : List A → F) (w : List A) :
    delta (fun u => c * f u) w = c * delta f w := by simp [delta,Finset.mul_sum,mul_left_comm]

theorem delta_squared (f : List A → F) (w : List A) : delta (delta f) w = 0 := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih =>
    rw [delta_cons]
    simp only [delta_cons,delta_sub,ih,sub_zero,sub_self]

/-- The front/back face formula satisfies the graded Leibniz rule in every characteristic. -/
theorem delta_cup (a : ℕ) (f g : List A → F) (w : List A) (hw : a+2 ≤ w.length) :
    delta (cup a f g) w = cup (a+1) (delta f) g w + (-1:F)^a * cup a f (delta g) w := by
  induction a generalizing f w with
  | zero =>
    obtain _|⟨x,w⟩ := w
    · simp at hw
    obtain _|⟨y,w⟩ := w
    · simp at hw
    rw [delta_cons]
    simp only [cup,List.take_succ_cons,List.take_zero,List.drop_zero,List.drop_succ_cons,delta_scale,
      delta_cons,delta_nil,sub_zero,pow_zero,one_mul]
    ring
  | succ a ih =>
    obtain _|⟨x,w⟩ := w
    · simp at hw
    have hh : a+2 ≤ w.length := by simp at hw;omega
    rw [delta_cons]
    have step : (fun u => cup (a+1) f g (x::u)) = cup a (fun t => f (x::t)) g := by
      funext u;simp [cup,List.take_succ_cons,List.drop_succ_cons]
    rw [step,ih _ _ hh]
    simp only [cup,List.take_succ_cons,List.drop_succ_cons,delta_cons,pow_succ]
    ring

end TopologicalFLM.Algorithms.TapeMachine.OrderedFaces
