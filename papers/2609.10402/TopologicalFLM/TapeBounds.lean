module

public import TopologicalFLM.BitTape

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine

/-- Monotone size bounds built from constants, the variable, sums and products. -/
inductive Bound
  | var | const (n : ℕ) | add (a b : Bound) | mul (a b : Bound)
namespace Bound
instance (n) : OfNat Bound n := ⟨const n⟩
instance : Add Bound := ⟨add⟩
instance : Mul Bound := ⟨mul⟩
def atSize : Bound → ℕ → ℕ
  | var,n => n
  | const k,_ => k
  | .add p q,n => atSize p n + atSize q n
  | .mul p q,n => atSize p n * atSize q n
instance : CoeFun Bound (fun _ => ℕ → ℕ) := ⟨atSize⟩
def comp : Bound → Bound → Bound
  | var,r => r
  | const k,_ => const k
  | .add p q,r => .add (comp p r) (comp q r)
  | .mul p q,r => .mul (comp p r) (comp q r)
@[simp] theorem comp_at (p q : Bound) (n : ℕ) : (p.comp q) n = p (q n) := by
  induction p <;> simp_all [comp,atSize]
@[simp] theorem num_at (a n : ℕ) : (ofNat(a) : Bound) n = a := rfl
@[simp] theorem const_at (a n : ℕ) : (const a) n = a := rfl
@[simp] theorem var_at (n : ℕ) : var n = n := rfl
@[simp] theorem plus_at (p q : Bound) (n) : (p+q) n = p n + q n := rfl
@[simp] theorem times_at (p q : Bound) (n) : (p*q) n = p n * q n := rfl
theorem mono (p : Bound) {n m} (h : n ≤ m) : p n ≤ p m := by
  induction p with
  | var => exact h
  | const => exact le_rfl
  | add a b i j => exact Nat.add_le_add i j
  | mul a b i j => exact Nat.mul_le_mul i j
theorem power (p : Bound) : ∃ k,∀ n,2 ≤ n → p n ≤ n^k := by
  induction p with
  | var => exact ⟨1,by simp⟩
  | const a => exact ⟨a,fun _ hn => (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hn a)⟩
  | add a b i j =>
    obtain ⟨r,hr⟩ := i;obtain ⟨s,hs⟩ := j
    refine ⟨(r+s)+1,fun n hn => ?_⟩
    have ha : a n ≤ n^(r+s) := (hr n hn).trans (by gcongr;omega)
    have hb : b n ≤ n^(r+s) := (hs n hn).trans (by gcongr;omega)
    simp only [atSize,pow_succ]
    have := Nat.mul_le_mul_left (n^(r+s)) hn;omega
  | mul a b i j =>
    obtain ⟨r,hr⟩ := i;obtain ⟨s,hs⟩ := j
    exact ⟨r+s,fun n hn => by rw [pow_add];exact Nat.mul_le_mul (hr n hn) (hs n hn)⟩
end Bound
open TapeMachine.Bound
variable {A B C E : Type} [Wire A] [Wire B] [Wire C] [Wire E]

def cost (p : Prog) (x : A) := (run p (enc x)).time
def Computes (p : Prog) (f : A → B) := ∀ x,(run p (enc x)).out = enc (f x)
theorem Computes.sized {p f} (h : Computes (A := A) (B := B) p f) (x) : size (f x) ≤ cost p x := by
  rw [size,←h x];exact out_bound _ _
/-- Existence of one fixed tape program and polynomial for all inputs. -/
def Poly (f : A → B) := ∃ (p : Prog) (t : Bound),Computes p f ∧ ∀ x : A,cost p x ≤ t (size x)

theorem bounded {f : A → B} (h : Poly f) : ∃ t : Bound,∀ x,size (f x) ≤ t (size x) := by
  obtain ⟨p,t,h,e⟩ := h
  exact ⟨t,fun x => (h.sized x).trans (e x)⟩

theorem Poly.wire {f : A → B} {g : A → C} (h : Poly f) (e : ∀ x,enc (f x) = enc (g x)) : Poly g := by
  obtain ⟨p,t,h,ht⟩ := h
  exact ⟨p,t,fun x => (h x).trans (e x),ht⟩
theorem Poly.congr {f g : A → B} (h : Poly f) (e : ∀ x,f x = g x) : Poly g := by rw [←funext e];exact h

theorem scan {f : A → B} (p : Prog) (h : ∀ x,run p (enc x) = tick (enc x) (enc (f x)))
    (t : Bound) (ht : ∀ x,size (f x) ≤ t (size x)) : Poly f := by
  refine ⟨p,16*(1+var+t),fun x => by simp [h,tick], fun x => ?_⟩
  simp only [cost,h,tick,add_zero]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (ht x) _)
theorem ident : Poly (fun x : A => x) := scan .copy (fun _ => rfl) var (fun _ => le_rfl)
theorem fixed (v : B) : Poly (fun _ : A => v) := scan (.lit (enc v)) (fun _ => rfl) (.const (size v)) (fun _ => le_rfl)
theorem left : Poly (fun x : A × B => x.1) :=
  scan .left (by rintro ⟨x,y⟩;simp [run]) var (by rintro ⟨x,y⟩;simp;omega)
theorem right : Poly (fun x : A × B => x.2) :=
  scan .right (by rintro ⟨x,y⟩;simp [run]) var (by rintro ⟨x,y⟩;simp)
theorem Poly.pair {f : A → B} {g : A → C} (h : Poly f) (j : Poly g) : Poly (fun x => (f x,g x)) := by
  obtain ⟨p,t,h,ht⟩ := h
  obtain ⟨q,u,j,hu⟩ := j
  refine ⟨.pair p q,64*(1+var+t+u),fun x => by simp [run,tick,h x,j x],fun x => ?_⟩
  have a := (h.sized x).trans (ht x); have b := (j.sized x).trans (hu x)
  have c := ht x; have d := hu x
  simp only [cost,size] at a b c d
  simp [cost,run,tick,h x,j x,size];omega

theorem seq_comp {p q} {f : A → B} {g : B → C} (h : Computes p f) (j : Computes q g) :
    Computes (.seq p q) (fun x => g (f x)) := fun x => by simp [run,tick,h x,j (f x)]
theorem seq_cost {p q} {f : A → B} (h : Computes p f) (x) :
    cost (.seq p q) x ≤ 32*(1+size x+cost p x+cost q (f x)) := by
  have := out_bound q (enc (f x))
  simp only [cost,run,tick,h x,size];omega
theorem Poly.comp {f : A → B} {g : B → C} (j : Poly g) (h : Poly f) : Poly (fun x => g (f x)) := by
  obtain ⟨p,t,h,ht⟩ := h;obtain ⟨q,u,j,hu⟩ := j
  refine ⟨.seq p q,32*(1+var+t+u.comp t),seq_comp h j,fun x => (seq_cost h x).trans ?_⟩
  have a := ht x
  have b := (hu (f x)).trans (u.mono ((h.sized x).trans a))
  simp;omega

theorem Poly.fst {f : E → A × B} (h : Poly f) : Poly (fun x => (f x).1) := left.comp h
theorem Poly.snd {f : E → A × B} (h : Poly f) : Poly (fun x => (f x).2) := right.comp h
theorem Poly.choose {f : A → B} {g j : A → C} (h : Poly f) (hg : Poly g) (hj : Poly j) :
    Poly (fun x => if size (f x)=0 then g x else j x) := by
  obtain ⟨p,t,h,ht⟩ := h;obtain ⟨q,u,hg,hu⟩ := hg;obtain ⟨r,v,hj,hv⟩ := hj
  refine ⟨.branch p r q,32*(1+var+t+u+v),fun x => ?_,fun x => ?_⟩
  · simp only [run,tick,h x,size,List.isEmpty_iff,List.length_eq_zero_iff]
    split_ifs <;> first | exact hg x | exact hj x
  have a := ht x;have b := hu x;have c := hv x
  have := out_bound q (enc x);have := out_bound r (enc x)
  simp only [cost,size] at a b c
  simp [cost,run,tick,size];split_ifs <;> omega

theorem Poly.cons {f : A → B} {g : A → List B} (h : Poly f) (j : Poly g) : Poly (fun x => f x::g x) :=
  (h.pair j).wire (fun _ => rfl)
theorem Poly.single {f : A → B} (h : Poly f) : Poly (fun x => [f x]) := h.cons (fixed [])
theorem append : Poly (fun x : List A × List A => x.1 ++ x.2) :=
  scan .cat (by rintro ⟨x,y⟩;simp [run]) var (by rintro ⟨x,y⟩;simp;omega)
theorem Poly.join {f g : A → List B} (h : Poly f) (j : Poly g) : Poly (fun x => f x ++ g x) :=
  append.comp (h.pair j)
end TopologicalFLM.Algorithms.TapeMachine
