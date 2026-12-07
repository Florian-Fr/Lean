module

public import TopologicalFLM.TapeLoops

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TapeMachine.Bound Function
variable {A B C E : Type} [Wire A] [Wire B] [Wire C] [Wire E]

theorem measure : Poly (size (A := A)) := scan .zeros (by
  intro x;unfold run
  change tick _ _ = tick _ (List.replicate (enc x).length false)
  generalize enc x = z
  congr 1;induction z with
  | nil => rfl
  | cons x xs ih => simp [ih,List.replicate_succ]) var (by simp)

theorem plus : Poly (fun x : ℕ × ℕ => x.1+x.2) :=
  scan .cat (by
    rintro ⟨a,b⟩;simp only [run,enc_pair,split_pack]
    change tick _ _ = tick _ (List.replicate (a+b) false)
    rw [List.replicate_add];rfl) var (by rintro ⟨a,b⟩;simp;omega)
theorem drop_nat (a b : ℕ) : drop (enc b) (enc a) = enc (a-b) := by
  induction a generalizing b with
  | zero => rw [Nat.zero_sub];cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => rw [Nat.succ_sub_succ_eq_sub];exact ih b

theorem minus : Poly (fun x : ℕ × ℕ => x.1-x.2) :=
  scan .minus (by rintro ⟨a,b⟩;simp [run,drop_nat]) var (by rintro ⟨a,b⟩;simp;omega)
theorem half_nat (n : ℕ) : half (enc n) = enc (n/2) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    rw [show (n+2)/2=n/2+1 by omega]
    exact congrArg (false :: ·) ih

theorem halve : Poly (fun n : ℕ => n/2) := scan .half (by simp [run,half_nat]) var (by simp;omega)
variable {f g : A → ℕ}
theorem Poly.plus (h : Poly f) (i : Poly g) : Poly (fun x => f x + g x) := TapeMachine.plus.comp (h.pair i)
theorem Poly.minus (h : Poly f) (i : Poly g) : Poly (fun x => f x - g x) := TapeMachine.minus.comp (h.pair i)
theorem Poly.inc (h : Poly f) : Poly (fun x => f x + 1) := h.plus (fixed 1)
theorem Poly.chooseZero {j k : A → B} (h : Poly f) (i : Poly j) (l : Poly k) :
    Poly (fun x => if f x=0 then j x else k x) := (h.choose i l).congr (by simp)
theorem Poly.chooseLE {j k : A → B} (h : Poly f) (u : Poly g) (i : Poly j) (l : Poly k) :
    Poly (fun x => if f x ≤ g x then j x else k x) :=
  ((h.minus u).chooseZero i l).congr (by simp [Nat.sub_eq_zero_iff_le])
theorem Poly.chooseEQ {j k : A → B} (h : Poly f) (u : Poly g) (i : Poly j) (l : Poly k) :
    Poly (fun x => if f x = g x then j x else k x) :=
  (h.chooseLE u (u.chooseLE h i l) l).congr (by intro x;split_ifs <;> first | rfl | omega)
theorem size_zero_list (xs : List A) : size xs=0 ↔ xs=[] := by cases xs <;> simp
theorem Poly.chooseList {f : A → List B} {j k : A → C} (h : Poly f) (i : Poly j) (l : Poly k) :
    Poly (fun x => if f x=[] then j x else k x) := (h.choose i l).congr (by simp [size_zero_list])

def rangeStep (x : ℕ × List ℕ) := (x.1+1,x.2++[x.1])
theorem range_eq (i : ℕ) : (rangeStep^[i]) (0,[]) = (i,List.range i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih,rangeStep,List.range_succ]
theorem ranges : Poly List.range := by
  have h : Poly rangeStep := left.inc.pair (right.join left.single)
  have h' := iter h (fixed (0,[])) ident (4*(var+1)*(var+1)) (by
    intro n i hi
    have hb := list_bound (List.range i) (m := n) (by simp;omega)
    rw [List.length_range] at hb
    rw [range_eq];simp
    have := Nat.mul_le_mul_right (2*n+1) hi
    nlinarith)
  exact h'.snd.congr (by simp [range_eq])
theorem Poly.ranges (h : Poly f) : Poly (fun x => List.range (f x)) := TapeMachine.ranges.comp h

def addStep (x : ℕ × ℕ) := (x.1,x.2+x.1)
theorem add_eq (i n : ℕ) : (addStep^[i]) (n,0) = (n,i*n) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply',ih,addStep,Nat.succ_mul]
theorem times : Poly (fun x : ℕ × ℕ => x.1*x.2) := by
  have h : Poly addStep := left.pair (right.plus left)
  have h' := iter (B := ℕ × ℕ) h (right.pair (fixed 0)) left (4*(var+1)*(var+1)) (by
    rintro ⟨n,m⟩ i hi
    rw [add_eq];simp
    have := Nat.mul_le_mul_right m hi
    dsimp at this
    nlinarith)
  exact h'.snd.congr (by simp [add_eq])
theorem Poly.times (h : Poly f) (i : Poly g) : Poly (fun x => f x * g x) := TapeMachine.times.comp (h.pair i)

def logStep (x : ℕ × ℕ) := if x.1/2 = 0 then x else (x.1/2,x.2+1)
theorem log_inv (n i : ℕ) (hi : i ≤ n) :
    let y := (logStep^[i]) (n,0)
    y.1+i ≤ n+1 ∧ y.2 ≤ i ∧ Nat.log 2 y.1 + y.2 = Nat.log 2 n := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    rw [iterate_succ_apply',logStep]
    split_ifs with h
    · dsimp only;omega
    have he := Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ ((logStep^[i]) (n,0)).1 by omega)
    dsimp only;omega

theorem logarithm : Poly (Nat.log 2) := by
  have h : Poly logStep := (halve.comp left).chooseZero ident ((halve.comp left).pair right.inc)
  have h' := iter h (ident.pair (fixed 0)) ident (4*(var+1)) (by
    intro n i hi
    obtain ⟨a,b,c⟩ := log_inv n i hi
    generalize (logStep^[i]) (n,0) = z at *
    obtain ⟨j,k⟩ := z
    simp at a b ⊢;omega)
  apply h'.snd.congr
  intro n
  obtain ⟨a,_,c⟩ := log_inv n n le_rfl
  rw [Nat.log_of_lt (by omega),zero_add] at c
  exact c
end TopologicalFLM.Algorithms.TapeMachine
