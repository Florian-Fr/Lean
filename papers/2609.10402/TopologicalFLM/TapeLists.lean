module

public import TopologicalFLM.TapeArithmetic

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TapeMachine.Bound Function
variable {A B C E : Type} [Wire A] [Wire B] [Wire C] [Wire E]

theorem tails : Poly (fun xs : List A => xs.tail) := scan .right (by
  intro xs;cases xs <;> simp [run,split]) var (by intro xs;cases xs <;> simp)
theorem heads : Poly (fun xs : List (List A) => xs.headD []) := scan .left (by
  intro xs;cases xs <;> simp [run,split]) var (by intro xs;cases xs <;> simp;omega)
omit [Wire A] in
theorem tail_iter (xs : List A) (n : ℕ) : (List.tail^[n]) xs = xs.drop n := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply,ih];cases xs <;> simp
theorem drop_size (xs : List A) (i : ℕ) : size (xs.drop i) ≤ size xs := by
  have h := size_append (xs.take i) (xs.drop i);rw [List.take_append_drop] at h;omega

def item (xs : List (List A)) (i : ℕ) := (xs.drop i).headD []
theorem item_poly : Poly (fun x : List (List A) × ℕ => item x.1 x.2) := by
  have h := iter (B := List (List A) × ℕ) tails left right var (by
    rintro ⟨s,n⟩ i _;rw [tail_iter];exact (drop_size _ _).trans (by simp;omega))
  exact (heads.comp h).congr (by simp [tail_iter,item])
theorem Poly.item {s : E → List (List A)} {i : E → ℕ} (h : Poly s) (j : Poly i) :
    Poly (fun x => item (s x) (i x)) := item_poly.comp (h.pair j)

def digits (c n : ℕ) := c*(Nat.log 2 n + 1)^2
theorem digit_poly (c : ℕ) : Poly (digits c) := by
  exact ((fixed c).times (logarithm.inc.times logarithm.inc)).congr (by simp [digits,pow_two])

theorem size_bool (b : Bool) : size b=0 ↔ b=false := by cases b <;> decide
theorem Poly.cond {f : A → Bool} {g h : A → B} (a : Poly f) (b : Poly g) (c : Poly h) :
    Poly (fun x => if f x then g x else h x) := (a.choose c b).congr (by intro x;simp [size_bool];cases f x <;> rfl)
theorem Poly.nonempty {s : E → List A} (h : Poly s) : Poly (fun x => decide (s x ≠ [])) :=
  (h.chooseList (fixed false) (fixed true)).congr (by intro x;split_ifs <;> simp_all)

def maxStep (f : A × ℕ → Bool) (x : A × ℕ × ℕ) :=
  (x.1,x.2.1+1,if f (x.1,x.2.1+1) then x.2.1+1 else x.2.2)
omit [Wire A] in
theorem max_step (f : A × ℕ → Bool) (a : A) (n : ℕ) :
    ((maxStep f)^[n]) (a,0,0) = (a,n,Nat.findGreatest (fun i => f (a,i)) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,maxStep,Nat.findGreatest_succ]

theorem Poly.greatest {l : A → ℕ} {f : A × ℕ → Bool} (h : Poly l) (j : Poly f) :
    Poly (fun a => Nat.findGreatest (fun i => f (a,i)) (l a)) := by
  have hs : Poly (maxStep f) :=
    left.pair (right.fst.inc.pair ((j.comp (left.pair right.fst.inc)).cond right.fst.inc right.snd))
  obtain ⟨t,ht⟩ := bounded h
  have he := iter hs (ident.pair (fixed (0,0))) h (4*(1+var+t)) (by
    intro x i hi
    rw [max_step];have := Nat.findGreatest_le (P := fun n => f (x,n) = true) i
    have := ht x;simp only [size_nat] at this
    simp;omega)
  exact he.snd.snd.congr (by simp [max_step])

/-- Bounded iteration in the middle of a polynomial pre- and post-processing phase. -/
theorem phases {f : B → B} {pre : A → ℕ × B} {post : B → C}
    (h : Poly pre) (j : Poly f) (v : Poly post) :
    ∃ (p : Prog) (t : Bound),Computes p (fun x => post ((f^[(pre x).1]) (pre x).2)) ∧
      ∀ (x : A) M,size x ≤ M → (pre x).1 ≤ M →
        (∀ i ≤ (pre x).1,size ((f^[i]) (pre x).2) ≤ M) → cost p x ≤ t M := by
  obtain ⟨p,t,h,ht⟩ := h;obtain ⟨q,u,j,hu⟩ := loop j;obtain ⟨r,w,v,hv⟩ := v
  refine ⟨.seq (.seq p q) r,2048*(1+var+t+u+w),seq_comp (seq_comp h j) v,?_⟩
  intro x M hM hn hi
  have h₁ := (ht x).trans (t.mono hM)
  have h₂ : cost q (pre x) ≤ u M := hu _ _ _ hn hi
  have h₃ := (hv _).trans (w.mono (hi _ le_rfl))
  have h₄ := seq_cost (q := q) h x
  have h₅ := seq_cost (q := r) (seq_comp h j) x
  simp only [times_at,plus_at,num_at,var_at]
  omega
end TopologicalFLM.Algorithms.TapeMachine
