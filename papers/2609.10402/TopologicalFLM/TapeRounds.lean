module

public import TopologicalFLM.TapePools

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Function TapeMachine.Bound
variable {F : Type} [Fintype F] [Wire F] (t : LinearKit F)
def width (F : Type) [Fintype F] [Wire F] := ∑ x : F,size x
def colBudget (F : Type) [Fintype F] [Wire F] : Bound := var*(2*(var*(2*const (width F)+1))+1)
theorem thin_bound (x : Label) (n : ℕ) (s : Columns F) :
    size ((t.ops x).thin n s) ≤ (colBudget F) (size x) := by
  have hb (v : F) : size v ≤ width F := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  obtain ⟨h₁,h₂⟩ := t.rank x n s
  change size _ ≤ size x * (2*(size x*(2*width F+1))+1)
  refine (list_bound _ ?_).trans (Nat.mul_le_mul_right _ h₁)
  intro v hv
  exact (list_bound v (fun a _ => hb a)).trans (Nat.mul_le_mul_right _ (h₂ v hv))

def round (r : ℕ) (x : Label × ℕ) (i : ℕ) : DataBoard F :=
  (x.1,⟨x.2,(t.ops x.1).rounds r x.2 i⟩)
omit [Fintype F] in
theorem round_iter (r : ℕ) (x : Label × ℕ) (i : ℕ) :
    ((update t r)^[i]) (round t r x 0) = round t r x i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih];rfl

theorem round_bound (r : ℕ) (x : Label × ℕ) (i : ℕ) :
    size (round t r x i) ≤ (2*var+1+frame var (colBudget F)) (size x) := by
  obtain ⟨a,D⟩ := x
  let m := (colBudget F) (size (a,D))
  have h : size (round t r (a,D) i).2 ≤ 2*D+1+(D+1)*(2*((D+1)*(2*m+1))+1) := by
    cases i with
    | zero => exact board_size (by simp)
    | succ n => exact board_size (fun _ _ => (thin_bound t ..).trans ((colBudget F).mono (by simp;omega)))
  have hD : D ≤ size (a,D) := by simp
  have ha : size a ≤ size (a,D) := by simp;omega
  have hh : size (round t r (a,D) i).2 ≤ (frame var (colBudget F)) (size (a,D)) := calc
    _ ≤ _ := h
    _ ≤ 2*size (a,D)+1+(size (a,D)+1)*(2*((size (a,D)+1)*(2*m+1))+1) := by gcongr
  change size (a,(round t r (a,D) i).2) ≤ 2*size (a,D)+1+_
  rw [size_pair];omega

def closed (r : ℕ) (x : Label × ℕ) : DataBoard F := round t r x (x.2+1)
theorem closed_poly (r) : Poly (closed t r) := by
  have hcol : Poly (fun _ : Indices (Label × ℕ) => ([] : Columns F)) := fixed []
  have hg := (right (A := Label) (B := ℕ)).board hcol
  have hpair := (left (A := Label) (B := ℕ)).pair hg
  have h : Poly (fun x => round t r x 0) := hpair
  have j := iter (update_poly t r) h right.inc (2*var+1+frame var (colBudget F)) (by
    intro x i _;rw [round_iter];exact round_bound t r x i)
  exact j.congr (fun x => round_iter t r x _)
end TopologicalFLM.Algorithms.TapeMachine
