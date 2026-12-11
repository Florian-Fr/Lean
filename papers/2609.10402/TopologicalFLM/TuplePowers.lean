module

public import TopologicalFLM.TupleDifferential

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Tuples
open TopComb

open Height Height.DoubleCover
variable {V : Type}

/-- Multiply a tuple cochain by a label on its first vertex. -/
def weight (b : V → F) (f : List V → F) : List V → F
  | [] => 0
  | x::xs => b x * f (x::xs)

theorem delta_weight (b : V → F) (f : List V → F) (x y : V) (l : List V) :
    delta (weight b f) (x::y::l) =
      (b y - b x)*f (y::l) + b x*delta f (x::y::l) := by
  rw [delta_cons (weight b f),delta_cons f]
  change b y * f (y::l) + delta (fun u => b x * f (x::u)) (y::l) = _
  rw [delta_mul]
  ring

/-- Successive coboundaries of first-vertex lifts give the cup powers of the sheet change. -/
def powers (b : V → F) : ℕ → List V → F
  | 0 => fun _ => 1
  | n+1 => delta (weight b (powers b n))

theorem powers_closed (b : V → F) (n : ℕ) (l : List V) (h : l.length = n+2) :
    delta (powers b n) l = 0 := by
  cases n with
  | zero => simp [powers,delta,h]
            decide
  | succ n => exact delta_squared _ _

theorem powers_step (b : V → F) (n : ℕ) (x y : V) (l : List V) (h : l.length = n) :
    powers b (n+1) (x::y::l) = (b y - b x)*powers b n (y::l) := by
  rw [powers,delta_weight,powers_closed b n _ (by simp [h]),mul_zero,add_zero]

theorem powers_flip (b : V → F) (s : V → V) (bs : ∀ x, b (s x) = b x+1)
    (n : ℕ) (l : List V) (h : l.length = n+1) : powers b n (l.map s) = powers b n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rcases l with _ | ⟨x,l⟩
    · simp at h
    rcases l with _ | ⟨y,u⟩
    · simp at h
    have hu : u.length = n := by simpa using h
    simp only [List.map_cons]
    rw [powers_step b n _ _ _ (by simpa using hu),powers_step b n _ _ _ hu,
      bs,bs,add_sub_add_right_eq_sub]
    exact congrArg ((b y - b x) * ·) (ih (y::u) (by simp [hu]))

/-- The tuple representative uses the same cup-product convention as singular cohomology. -/
theorem powers_consecutive (b : V → F) (n : ℕ) (v : Fin (n+2) → V) :
    powers b (n+1) (List.ofFn v) = consecutive n (fun i => b (v i)) := by
  let w : Fin (n+1) → V := fun i => v i.succ
  have tail : List.ofFn w = v 1 :: List.ofFn (fun i : Fin n => w i.succ) := List.ofFn_succ
  rw [List.ofFn_succ (f := v)]
  change powers b (n+1) (v 0 :: List.ofFn w) = _
  rw [tail,powers_step b n _ _ _ List.length_ofFn,←tail]
  cases n with
  | zero => simp [powers,consecutive]
  | succ n => exact congrArg ((b (v 1) - b (v 0)) * ·) (powers_consecutive b n w)

end TopologicalFLM.Algorithms.Sheets.Tuples
